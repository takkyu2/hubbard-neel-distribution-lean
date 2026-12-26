module

public import Hubbard.SymbolRead

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion
namespace Readout

open Rotations
variable {p : ProbabilityMeasure Axis}

open Record
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)

open Cube.Polynomial Record.Signal

variable (α : X → ℝ) (i j : X) (Y : Finset X)


omit [Fintype X] in
theorem in_rem {k : X} : k ∈ remSites i j Y ↔ k ∈ Cube.away Y i j := by
  simp [remSites,Cube.away,and_comm,and_left_comm,and_assoc]

theorem path_data {d : ℕ} (h : Current.Walk G Y i j d) : i ≠ j ∧ i ∈ Y ∧ j ∈ Y := by
  induction h with
  | adjacent hi hj hij _ => exact ⟨hij,hi,hj⟩
  | step _ hl _ hil _ ih => exact ⟨hil,ih.2.1,hl⟩

variable (hp : Mixed.Uniform p)
include hp

theorem admissible {d H : ℕ} {θ ξ : ℝ} (im : Bool)
    (hw : Current.Walk G Y i j d) (hd : 4*d+1 ≤ H)
    (hθ : ∀ k ∈ Y, |α k| ≤ θ) (hξ : ∑ k ∈ Y, |α k| ≤ ξ) :
    (entry G α i j Y p im d).Within G Y 0 H θ ξ := by
  refine ⟨hw,by simp [entry],?_,by simp [entry],hd,⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
    exact (in_rem i j Y).mp hk
  · simp only [entry,emitList,List.map_map,Function.comp_def,emitter]
    simpa [remSites] using Finset.nodup_toList ((Y.erase i).erase j)
  · intro e he
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
    obtain ⟨ha,hc⟩ := estimate_emitter G hp k (α k)
    exact ⟨ha,hc.trans (hθ k ((in_rem i j Y).mp hk).1)⟩
  simp only [entry,Signal.amplitude,emitList,List.map_map,Function.comp_def,remSites,Finset.sum_map_toList]
  exact (Finset.sum_le_sum (fun k _ => (estimate_emitter G hp k (α k)).2)).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg ((Finset.erase_subset _ _).trans
      (Finset.erase_subset _ _)) (fun _ _ _ => abs_nonneg _)).trans hξ)

end Readout
end Hubbard.Electron
