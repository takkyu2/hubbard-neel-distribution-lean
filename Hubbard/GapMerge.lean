module

public import Hubbard.GapMotion

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
open Mask
variable {o} {G : Lattice X} {d m n : ℕ}

variable {b b' c : ℝ}

open ChargeFlow Support
variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {Y Ω : Finset (Site L)} {V : Operator (Site L)} {p : Site L}
local notation "Λ" => squareBox he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {W : Operator (Site L) →L[ℝ] E} {T r e R J : ℝ} {q : ℕ}

variable {δ : ℝ}

variable {a : Bond L} {x₀ y₀ : Site L}

open Set
variable {N : ℕ} {u P : ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] E}
local notation "H₀" => K he ω r e
local notation "Hs" => spinGenerator he ω

variable {v t : ℝ} {f g : ℝ → E}



def mergeCost (he : Even (L+3)) (Ω : Finset (Site L)) (T r J δ R : ℝ) (q : ℕ) :=
  (Ω.card:ℝ) * (δ + burst r J q * R) + swing he Ω r J R * T

/-- The earlier slot and all exterior insertions may be included in Z. The
one-sided projection makes the remaining atomic motion contractive. -/
theorem merge_gap (hv : v ∈ Icc 0 t) (hw : Window T r J δ q) (hR : 0 ≤ R)
    (hV : Circuit ω Λ (Halo.grow Y n) d V)
    (h : Clears he ω (Halo.grow Y n) T r δ q (backwards (Z v)))
    (hd : ∀ s ∈ Icc 0 v, HasDerivAt (fun z => Z z (clean (Halo.grow Y n) * V))
      (Z s (bracket H₀ (clean (Halo.grow Y n) * V))) s)
    (hs : ∀ s ∈ Icc 0 v, Priced he ω Y n d 1 q J R (Z s)) :
    ‖Z v V‖ ≤ ‖Z 0 (clean (Halo.grow Y n) * V)‖ + mergeCost he (Halo.grow Y n) t r J δ R q := by
  have hJ := zero_le_one.trans hw.scale
  have hg := h.left_clean hw hR (hs v ⟨hv.1,le_rfl⟩) hV
  have hc := (Circuit.mask (.clean _)).prefix hV rfl
  obtain ⟨k,_,hk⟩ := hV.left_level
  have hh := level_motion hv.1 hJ hR hc hk (by omega) hd (fun s hst => by
    simpa only [pow_one] using hs s hst 1 le_rfl (show 1 < q from hw.size))
  have h₁ := (norm_le_norm_sub_add ..).trans (add_le_add_left hh _)
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at h₁
  have h₂ := (norm_le_norm_sub_add ..).trans (add_le_add hg h₁)
  have hdec : Real.exp ((↑(-(k:ℤ)):ℝ)/2 * v) ≤ 1 := by
    rw [Real.exp_le_one_iff,Int.cast_neg]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)) hv.1
  have ht := mul_le_mul_of_nonneg_left hv.2
    (show 0 ≤ swing he (Halo.grow Y n) r J R by unfold swing;positivity)
  unfold mergeCost
  linarith only [h₂,ht,mul_le_of_le_one_left
    (norm_nonneg (Z 0 (clean (Halo.grow Y n) * V))) hdec]



/-- A merging interval has one moving insertion. The second, fixed insertion
and all other labels are already part of the linear functional. -/
structure Corridor (he : Even (L+3)) (ω : Ordering (Site L)) (Ω : Finset (Site L))
    (t T r e δ : ℝ) (q : ℕ) (Z : ℝ → Operator (Site L) →L[ℝ] E) : Prop where
  bound : ∀ s ∈ Icc 0 t, ∀ d B, Circuit ω (squareBox he) Ω d B → ‖Z s B‖ ≤ 1
  clean : ∀ s ∈ Icc 0 t, Clears he ω Ω T r δ q (backwards (Z s))
  evolve : ∀ s ∈ Icc 0 t, ∀ d B, Circuit ω (squareBox he) Ω d B →
    HasDerivAt (fun z => Z z B) (Z s (bracket (K he ω r e) B)) s

omit [CompleteSpace E] in
theorem Corridor.mono (h : Corridor he ω Ω t T r e δ q Z) {D : Finset (Site L)}
    (hd : D ⊆ Ω) : Corridor he ω D t T r e δ q Z :=
  ⟨fun s hs _ _ g => h.bound s hs _ _ (g.mono hd),
    fun s hs => (h.clean s hs).mono hd,fun s hs _ _ g => h.evolve s hs _ _ (g.mono hd)⟩

def Affordable (he : Even (L+3)) (Ω : Finset (Site L)) (t r J δ R : ℝ) (q : ℕ) :=
  ∀ S ⊆ Ω, ∀ M, R ≤ M → mergeCost he S t r J δ M q ≤ M/2



/-- Solve the inequalities in descending order of the number of extra hops.
The second q generations only need the deterministic unit bound. -/
theorem Corridor.merge (h : Corridor he ω (Halo.grow Y (n+(q+q))) t T r e δ q Z)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (ht : 1 ≤ J^q * R)
    (ha : Affordable he (Halo.grow Y (n+q)) t r J δ R q)
    (hs : Priced he ω Y n d 0 q J (R/2) (Z 0)) :
    ∀ s ∈ Icc 0 t, Priced he ω Y n d 0 (q+q) J R (Z s) := by
  let P (j : ℕ) := j < q+q → ∀ s ∈ Icc 0 t, ∀ k ≤ d+j, ∀ B,
    Circuit ω Λ (Halo.grow Y (n+j)) k B → ‖Z s B‖ ≤ J^j * R
  have hJ := zero_le_one.trans hw.scale
  have base (j : ℕ) (hj : q ≤ j) : P j := by
    intro hu s hv k hk B hB
    refine (h.bound s hv _ _ (hB.mono (Halo.grow_mono _ (by omega)))).trans
      (ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw.scale hj) hR))
  have all (j : ℕ) : P j := by
    refine Nat.strong_decreasing_induction (P:=P) ⟨q,fun m h => base m h.le⟩ ?_ j
    intro l ih
    by_cases hu : q ≤ l
    · exact base l hu
    intro hl s hv k hk B hB
    have hM := le_mul_of_one_le_left hR (one_le_pow₀ (n:=l) hw.scale)
    have hS := h.mono (Halo.grow_mono _ (show n+l ≤ n+(q+q) by omega))
    have hB' := (Circuit.mask (.clean _)).prefix hB rfl
    have hstep : ∀ u ∈ Icc 0 s, Priced he ω Y (n+l) k 1 q J (J^l * R) (Z u) := by
      intro u hU z hz hn i hi C hC
      rw [Nat.add_assoc] at hC
      rw [← mul_assoc,← pow_add,Nat.add_comm z l]
      exact ih (l+z) (by omega) (by omega) u ⟨hU.1,hU.2.trans hv.2⟩ i (by omega) C hC
    have h₁ := merge_gap hv hw (hR.trans hM) hB (hS.clean s hv)
      (fun u hu => hS.evolve u ⟨hu.1,hu.2.trans hv.2⟩ _ _ hB') hstep
    have h₂ := ha _ (Halo.grow_mono _ (show n+l ≤ n+q by omega)) _ hM
    have h₃ := hs l (Nat.zero_le _) (by omega) k hk _ hB'
    exact h₁.trans ((add_le_add h₃ h₂).trans_eq (by ring))
  exact fun s hv j _ hj => all j hj s hv


end Charge
end Hubbard.Electron
