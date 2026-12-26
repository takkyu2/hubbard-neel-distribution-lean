module

public import Hubbard.Radius
public import Hubbard.Trial.Floor
public import Hubbard.Trial.PanelsCredit

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

theorem radius_lower : 81 / 10000 ≤ R^2 := by
  have he := Dots.Atlas.Invoice.neel Dots.Atlas.Singlet.credit (by norm_num : (0:ℝ) < 1/2)
  norm_num at he
  rw [R,div_pow]
  norm_num
  exact he

theorem radius_pos : 0 < R := by nlinarith [radius_lower,radius_nonneg]

end Hubbard
