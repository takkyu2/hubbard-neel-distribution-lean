module

public import Hubbard.FinitePhases

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {G D : Type} {χ : G → D → ℂ} {w : G → ℝ}
  {f g : D → ℂ} {A B : ℝ}
variable {ι : Type} [DecidableEq ι] {s E : Finset ι} {i : ι} {K : ℕ}

def diffAt (F : Finset ι → ℂ) (s : Finset ι) : ℂ :=
  ∑ A ∈ s.powerset, (-1:ℂ)^(s.card + A.card) * F A

def small (s : Finset ι) (K : ℕ) := s.powerset.filter (fun A => A.card ≤ K)

def extend (s : Finset ι) (K : ℕ) (F : Finset ι → ℂ) :=
  ∑ A ∈ small s K, diffAt F A

theorem diff_insert (hi : i ∉ s) (F : Finset ι → ℂ) :
    diffAt F (insert i s) = diffAt (fun A => F (insert i A)) s - diffAt F s := by
  unfold diffAt
  rw [sum_powerset_insert hi,card_insert_of_notMem hi,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro A hA
  have hi' : i ∉ A := fun h => hi (mem_powerset.mp hA h)
  rw [card_insert_of_notMem hi',show s.card+1+A.card = s.card+A.card+1 by omega,
    show s.card+1+(A.card+1) = s.card+A.card+2 by omega,pow_succ,pow_add]
  ring

theorem inversion (s : Finset ι) (F : Finset ι → ℂ) : ∑ A ∈ s.powerset, diffAt F A = F s := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp [diffAt]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi]
    have hh : (∑ A ∈ s.powerset, diffAt F (insert i A)) =
        ∑ A ∈ s.powerset, (diffAt (fun J => F (insert i J)) A - diffAt F A) :=
      sum_congr rfl fun A hA => diff_insert (fun h => hi (mem_powerset.mp hA h)) F
    rw [hh,sum_sub_distrib,ih,ih]
    abel

theorem extend_eq (he : E ⊆ s) (hk : E.card ≤ K) {F : Finset ι → ℂ}
    (h : ∀ i ∈ s, i ∉ E → ∀ J, F (insert i J) = F J) :
    extend s K F = F E := by
  rw [extend,← inversion E F]
  symm
  apply sum_subset
  · intro A hA
    have ht := mem_powerset.mp hA
    exact mem_filter.mpr ⟨mem_powerset.mpr (ht.trans he),(card_le_card ht).trans hk⟩
  intro A hA hbad
  have hu := mem_powerset.mp (mem_filter.mp hA).1
  obtain ⟨i,hi,hi'⟩ := not_subset.mp (mt mem_powerset.mpr hbad)
  have hh := diff_insert (notMem_erase i A) F
  rw [insert_erase hi,funext (h i (hu hi) hi'),sub_self] at hh
  exact hh

theorem small_card (s : Finset ι) (K : ℕ) :
    (small s K).card ≤ (K+1) * (s.card+1)^K := by
  have hh : small s K ⊆ (range (K+1)).biUnion (fun j => powersetCard j s) := by
    intro A hA
    obtain ⟨ha,hk⟩ := mem_filter.mp hA
    exact mem_biUnion.mpr ⟨A.card,mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨mem_powerset.mp ha,rfl⟩⟩
  refine (card_le_card hh).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g:=fun _ => (s.card+1)^K) (fun j hj => ?_)).trans_eq (by simp)
  rw [card_powersetCard]
  exact (Nat.choose_le_pow _ _).trans <|
    (Nat.pow_le_pow_left (Nat.le_succ s.card) _).trans <|
    Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))

def overhead (s : Finset ι) (K : ℕ) := ((K:ℝ)+1) * ((s.card:ℝ)+1)^K * 2^K

variable [AddMonoid G]

omit [DecidableEq ι] in
theorem diff_bound (h : Law χ w) {F : Finset ι → D → ℂ}
    (hf : ∀ J ⊆ s, Wiener χ w (F J) A) :
    Wiener χ w (fun t => diffAt (fun J => F J t) s) (2^s.card * A) := by
  have hu (J) (hj : J ∈ s.powerset) : Wiener χ w (fun t =>
      (-1:ℂ)^(s.card+J.card) * F J t) A := by
    simpa only [norm_pow,norm_neg,norm_one,one_pow,one_mul] using
      (h.const ((-1:ℂ)^(s.card+J.card))).wiener.mul (hf J (mem_powerset.mp hj)) h
  simpa only [diffAt,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat] using
    Wiener.sum s.powerset hu h

theorem extend_bound (h : Law χ w) {F : Finset ι → D → ℂ}
    (ha : 0 ≤ A) (hf : ∀ J ⊆ s, J.card ≤ K → Wiener χ w (F J) A) :
    Wiener χ w (fun t => extend s K (fun J => F J t)) (overhead s K * A) := by
  have hu (T) (ht : T ∈ small s K) :
      Wiener χ w (fun t => diffAt (fun J => F J t) T) (2^K * A) := by
    obtain ⟨ht',hc⟩ := mem_filter.mp ht
    exact (diff_bound h (F:=F) (s:=T) (fun J hj =>
      hf J (hj.trans (mem_powerset.mp ht')) ((card_le_card hj).trans hc))).mono
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc) ha)
  apply (Wiener.sum (small s K) hu h).mono
  rw [sum_const,nsmul_eq_mul,overhead,mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast small_card s K

end Hubbard.Trig
