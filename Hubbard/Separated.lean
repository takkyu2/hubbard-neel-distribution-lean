module

public import Hubbard.SparseRow

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace Set

namespace Hubbard.Flip
open Motion

variable {S B : Type} [Fintype S] [NormedRing B] [NormedAlgebra ℂ B]



open Circuit
variable {J : Type} {P : J → (S → B) →L[ℂ] (S → B)} {d : ℕ}
    {A D : S → B} {b c : ℝ}
variable {v : S → ℝ} {r K : ℝ} {f : S → B}

variable [Fintype J]

def tax (p : J → S → Prop) (r a : ℝ) (s : S) : ℝ :=
  ∑ j, (a + if p j s then 0 else 2*r)

omit [Fintype S] in
theorem tax_first {p : J → S → Prop} {s : S} (h : ∀ j, p j s) :
    tax p r b s = Fintype.card J*b := by simp [tax,h]

omit [Fintype S] in
theorem tax_step {p : J → S → Prop} {s t : S} {j : J}
    (hr : 0 ≤ r) (hr' : 2*r ≤ 1)
    (h : ∀ i, i ≠ j → (p i t ↔ p i s)) :
    tax p r b t ≤ tax p r b s+1 := by
  unfold tax
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i => b + if p i s then 0 else 2*r) (Finset.mem_univ j)]
  have he : ∑ i ∈ Finset.univ.erase j, (b + if p i t then 0 else 2*r) =
      ∑ i ∈ Finset.univ.erase j, (b + if p i s then 0 else 2*r) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [h i (Finset.mem_erase.mp hi).1]
  rw [he]
  split_ifs <;> linarith

def price (d : ℕ) (r b c : ℝ) := 3*(c+(2/8^d+6*r)*b)+6*r^2



variable [CompleteSpace B] {p : J → S → Prop} {E : J → S → B} {C : J → B}
    {s₀ : S}

/-- A separated family needs only the cost of each residual, its value
at the identity, and a phase bound independent of the number of labels. -/
theorem separated (hs : ∀ i, p i s₀) (hr : 0 ≤ r) (hr' : 2*r ≤ 1)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : ∀ j, regular (P j)) (hcom : ∀ i j, Commute (P i) (P j))
    (hm : ∀ i j, Commute (C i) (C j))
    (hno : ∀ i j, i ≠ j → leaves (P i) (keep B (p j)))
    (ha : ∀ j, ∀ t ∈ Icc (0:ℝ) 1,
      Rate (fun s => tax p r (price d r b c) s*t) (P j) r)
    (hu : ∀ j, ‖C j‖ ≤ r)
    (he : ∀ j s, p j s → A s*C j-P j A s = E j s*A s)
    (hD : ∀ j, Cost P d (E j) b)
    (h1 : ∀ j, ‖E j s₀‖ ≤ c)
    (h0 : ∀ s, ‖U (∑ i, P i) 1 A s‖ ≤ 1) :
    ‖A s₀ * exp (∑ i, C i)‖ ≤ Real.exp (Fintype.card J * price d r b c) := by
  let a := price d r b c
  let q : J → S → ℝ := fun _ _ => c+(2/8^d+6*r)*b
  have h : OpenControl P A E C p (tax p r a) q r := by
    refine ⟨hp,hcom,hm,fun j => leaves.sum _ (fun i hi =>
      hno i j (Finset.mem_erase.mp hi).1),he,⟨hr,by linarith⟩,hu,ha,
      fun _ _ _ => by unfold q; positivity,?_,?_⟩
    · intro j s _ t ht g k hk hf
      have hz : ‖1-(t:ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.2)]
        exact sub_le_self _ ht.1
      refine ((hD j).row (Finset.univ.erase j) hr hr' hcom (fun i => ha i t ht) hf hk hz s s₀).trans ?_
      unfold q a
      exact mul_le_mul_of_nonneg_left (add_le_add (h1 j) le_rfl) (by positivity)
    intro s
    unfold tax q a price
    refine Finset.sum_le_sum fun j _ => ?_
    split
    · rw [add_zero]
    · exact le_add_of_nonneg_left (by positivity)
  simpa only [tax_first hs,a] using h.interpolate h0 s₀



variable [CommMonoid S] {I : Type} [Fintype I] {k : I → S} {a : I → ℝ}

omit [Fintype S] [CompleteSpace B] [Fintype J] in
theorem leaves_keep (p : S → Prop) (a : I → ℝ) (k : I → S)
    (h : ∀ i s, p (k i*s) ↔ p s) :
    leaves (source B a k) (keep B p) :=
  leaves_source a k fun i s => by simp only [keep,h i s]

omit [Fintype S] [CompleteSpace B] in
theorem rate_tax (hr : 0 ≤ r) (hr' : 2*r ≤ 1)
    (hv : (∑ i, |a i|)*Real.exp 1 ≤ r)
    {j : J} (h : ∀ i y, y ≠ j → ∀ s, p y (k i*s) ↔ p y s)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Rate (fun s => tax p r b s*t) (source B a k) r := by
  apply Rate.mono _ hv
  refine source_rate a k fun i s => ?_
  have hh := tax_step (p:=p) (b:=b) (s:=s) (j:=j) hr hr'
    (fun y hy => h i y hy s)
  have := mul_le_mul_of_nonneg_right hh ht.1
  linarith only [this,ht.2]

end Hubbard.Flip
