module

public import Hubbard.ReadFlags

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)
    {i j k : X} {p : ProbabilityMeasure Axis} {A : Operator X}

open IMS IMS.Frame
variable {ι : Type} [Fintype ι] {l : ι → Space X → ℝ} {s : Space X → ℝ}
    {Y : ι → Finset X} {a : ι → ℝ} {B H₀ b : ℝ} {S : Finset X}

def Touch (i j : X) (r r' : Space X) : Prop :=
  ∀ k, k ≠ i → k ≠ j → r k = r' k

def Slope (S : Finset X) (s : Space X → ℝ) (b : ℝ) : Prop :=
  ∀ i d r r', Touch i (G.next i d) r r' → |s r-s r'| ≤ if i ∈ S then b else 0

structure Cost (Y : ι → Finset X) (a : ι → ℝ) (l : ι → Space X → ℝ) (B H : ℝ) : Prop where
  positive : 0 ≤ B
  site : ∀ i, ∑ j, incident Y a i j ^ 2 ≤ 1/2
  space : ∀ j, (Y j).card * a j ^ 2 ≤ B
  cost : ∀ i d r r', Touch i (G.next i d) r r' → ∀ j,
    |l j r - l j r'| ≤ 1 ∧ (l j r - l j r') ^ 2 ≤ H^2 * incident Y a i j ^ 2

omit [Fintype X] in
theorem touch_record {i j : X} {p q : Config X} (h : Step i j p q) (r : Space X) :
    Touch i j (record p r) (record q r) := by
  intro k hk hk'
  simp only [record,h k hk hk']

variable {G}

omit [Fintype X] in
theorem Slope.pull (h : Slope G S s b) (r : Space X) :
    Oscillation G S (fun q => s (record q r)) b :=
  fun _ _ _ _ he => h _ _ _ _ (touch_record he r)

omit [Fintype X] in
theorem Cost.pull (h : Cost G Y a l B H₀) (r : Space X) :
    Budget G Y a (fun j q => l j (record q r)) B H₀ :=
  ⟨h.positive,h.site,h.space,fun _ _ _ _ he => h.cost _ _ _ _ (touch_record he r)⟩

end Readout
end Hubbard.Electron
