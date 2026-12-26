module

public import Hubbard.TiltSymbols
public import Hubbard.Halo

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations IMS IMS.Frame
variable {X : Type} [Fintype X] {G : Lattice X} {o : Ordering X}
    {i j k : X} {p : ProbabilityMeasure Axis} {A : Operator X}
    {s : Space X → ℝ} {b C w t u v : ℝ} {S : Finset X}
    {ψ φ : Ket X}
variable {L : ℕ} {he : Even (L+3)} {ι : Type} {I : Finset ι} {Z : ι → Finset X}
  {D : ι → Space X → ℝ} {r r' : Space X}

omit [Fintype X] in
theorem Slope.smul (h : Slope G S s b) (c : ℝ) :
    Slope G S (fun r => c * s r) (|c| * b) := by
  intro i d r r' hr
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left (h _ _ _ _ hr) (abs_nonneg c)).trans_eq
    (by split <;> simp)

omit [Fintype X] in
theorem Slope.disjoint_sum (hd : (I : Set ι).PairwiseDisjoint Z)
    (h : ∀ j ∈ I, Slope G (Z j) (D j) b) :
    Slope G (I.biUnion Z) (fun r => ∑ j ∈ I, D j r) b := by
  intro i d r r' hr
  rw [← sum_sub_distrib]
  by_cases hi : i ∈ I.biUnion Z
  · rw [ite_eq_left hi]
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
    rw [sum_eq_single_of_mem j hj]
    · simpa only [ite_eq_left hij] using h j hj _ _ _ _ hr
    intro k hk hk'
    have hn : i ∉ Z k := fun hi => Finset.disjoint_left.mp (hd hk hj hk') hi hij
    exact abs_nonpos_iff.mp (by simpa [hn] using h k hk _ _ _ _ hr)
  rw [ite_eq_right hi]
  have hz : ∀ j ∈ I, i ∉ Z j := fun j hj hx => hi (mem_biUnion.mpr ⟨_,hj,hx⟩)
  exact abs_nonpos_iff.mpr (sum_eq_zero fun j hj => abs_nonpos_iff.mp
    (by simpa [hz j hj] using h j hj _ _ _ _ hr))

omit [Fintype X] in
theorem SiteBound.pair (h : SiteBound s (fun _ => b)) (hr : Touch i j r r') :
    |s r - s r'| ≤ 2*b := by
  let u := Function.update r i (r' i)
  have ha : ∀ z, z ≠ i → r z = u z := fun z hz => (Function.update_of_ne hz _ _).symm
  have hc : ∀ z, z ≠ j → u z = r' z := by
    intro z hz
    by_cases h : z = i
    · subst z;simp [u]
    exact (ha z h).symm.trans (hr z h hz)
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (h _ _ _ ha) (h _ _ _ hc))

theorem SiteBound.slope {A : Finset (Site L)} {s : Space (Site L) → ℝ}
    (he : Even (L+3)) (h : SiteBound s (fun _ => b)) (hd : DependsOn s A) :
    Slope (squareBox he) (Halo.grow A 1) s (2*b) := by
  intro i d r r' hr
  split
  · exact h.pair hr
  rename_i hi
  suffices s r = s r' by simp [this]
  apply hd
  intro z hz
  exact hr z (fun e => hi (e ▸ Halo.self A 1 hz))
    (fun e => hi (mem_biUnion.mpr ⟨z,hz,Halo.symm (e.symm ▸ Halo.next he i d)⟩))

theorem space_size {A : Finset (Site L)} :
    ((Halo.grow A 1).card:ℝ) ≤ A.card*9 := by
  exact_mod_cast (show (Halo.grow A 1).card ≤ A.card*9 from Halo.grow_card A 1)

omit [Fintype X] in
theorem match_once [Fintype ι] {f : ι → X} (hf : Function.Injective f) (i : X) :
    (∑ j, if f j = i then (1:ℝ) else 0) ≤ 1 := by
  by_cases h : i ∈ Set.range f
  · obtain ⟨k,rfl⟩ := h
    simp [hf.eq_iff]
  have hh : ∀ j, f j ≠ i := fun j hj => h ⟨j,hj⟩
  simp [hh]

omit [Fintype X] in
theorem site_pairs [Fintype ι] {f g : ι → X} (hf : Function.Injective f)
    (hg : Function.Injective g) {d : Axis → Axis → ℝ} (hc : 0 ≤ C) (hd : ∀ u v, |d u v| ≤ C) :
    SiteBound (fun r => ∑ j, d (r (f j)) (r (g j))) (fun _ => 4*C) := by
  intro i r r' he
  have h (j : ι) : |d (r (f j)) (r (g j)) - d (r' (f j)) (r' (g j))| ≤
      2*C*((if f j = i then (1:ℝ) else 0) + (if g j = i then (1:ℝ) else 0)) := by
    have h₀ := (abs_sub _ _).trans (add_le_add (hd (r (f j)) (r (g j)))
      (hd (r' (f j)) (r' (g j))))
    by_cases hx : f j = i
    · rw [ite_eq_left hx];split <;> linarith
    by_cases hy : g j = i
    · rw [ite_eq_right hx,ite_eq_left hy];linarith
    simp [hx,hy,he _ hx,he _ hy]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => h j).trans ?_)
  rw [← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (match_once hf i) (match_once hg i))
    (by positivity : 0 ≤ 2*C)).trans_eq (by ring)

omit [Fintype X] in
theorem SiteBound.sum (h : ∀ j ∈ I, SiteBound (D j) (fun _ => b)) :
    SiteBound (fun r => ∑ j ∈ I, D j r) (fun _ => I.card*b) := by
  intro i r r' he
  rw [← sum_sub_distrib,← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul I _ b
    fun j hj => h j hj i _ _ he)

end Readout
end Hubbard.Electron
