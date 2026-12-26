module

public import Hubbard.RemovedLabels

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations IMS IMS.Frame
variable {X ι κ : Type} [Fintype ι] {l l' : ι → Space X → ℝ} {s : Space X → ℝ}
    {Y : ι → Finset X} {a : ι → ℝ} {B H W b C : ℝ} {S : Finset X}
    {D : κ → Space X → ℝ} {A A' : Finset ι} {U : Finset κ} {M : ι → Finset κ}
    {r : Space X}
variable [Fintype X] [Fintype κ] {G : Lattice X} {Z : κ → Finset X}

def active (A : Finset ι) (v : ι → ℝ) (i : ι) := if i ∈ A then v i else 0

def react (A : Finset ι) (l : ι → Space X → ℝ) (i : ι) (r : Space X) :=
  active A (fun j => l j r) i

omit [Fintype X] [Fintype ι] in
theorem react_eq (l : ι → Space X → ℝ) (r : Space X) (i : ι) (hi : i ∈ A) :
    react A l i r = l i r := by simp only [react,active,hi,ite_true]

omit [Fintype X] [Fintype ι] in
theorem react_cont (h : ∀ j, Continuous (l j)) (A : Finset ι) (j : ι) :
    Continuous (react A l j) := by
  unfold react
  by_cases hj : j ∈ A
  · simpa only [active,hj,ite_true] using (h j)
  simp only [active,hj,ite_false]
  exact continuous_const

omit [Fintype X] in
theorem Cost.active (h : Cost G Y a l B H) (A : Finset ι) :
    Cost G Y (active A a) (react A l) B H := by
  refine ⟨h.positive,fun i => le_trans (sum_le_sum fun j _ => ?_) (h.site i),?_,?_⟩
  · by_cases hj : j ∈ A
    · simp [incident,Readout.active,hj]
    simp only [incident,Readout.active,hj,ite_false,ite_self]
    exact (zero_pow (by decide : 2 ≠ 0)).le.trans (sq_nonneg _)
  · intro j
    by_cases hj : j ∈ A
    · simpa [Readout.active,hj] using h.space j
    simpa [Readout.active,hj] using h.positive
  intro i d r r' hr j
  by_cases hj : j ∈ A
  · simpa only [react,incident,Readout.active,hj,ite_true] using h.cost i d r r' hr j
  simp [incident,react,Readout.active,hj]

omit [Fintype X] in
theorem Controls.restrict (h : Controls G Z D S Y a s l W b B H C) (A : Finset ι) :
    Controls G Z D S Y (active A a) s (react A l) W b B H C := by
  refine ⟨h.overlap,h.slope,h.pos,h.le_one,h.score,h.cost.active A,?_,h.cs,
    react_cont h.cl A,h.symbol⟩
  intro j
  by_cases hj : j ∈ A
  · simpa [active,hj] using h.logits j
  simp [active,hj]

omit [Fintype X] in
theorem fee_active (Y : ι → Finset X) (a : ι → ℝ) (l : ι → Space X → ℝ)
    (A : Finset ι) (r : Space X) :
    fee Y (active A a) (react A l) r =
      ∑ j ∈ A, (Y j).card * a j ^ 2 * probability (l j r) := by
  rw [fee,← sum_subset (subset_univ A) (by intro j _ hj;simp [active,hj])]
  exact sum_congr rfl fun j hj => by rw [react_eq _ _ _ hj];simp [active,hj]

end Readout
end Hubbard.Electron
