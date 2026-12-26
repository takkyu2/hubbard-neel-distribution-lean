module

public import Hubbard.DeepStep
public import Hubbard.HeatCurrent

@[expose] public section
noncomputable section
open Classical Filter Topology
namespace Hubbard.Electron.Charge

open Real
variable {a b u v x y z : ℝ} {m q : ℕ}

open XY ChargeFlow Exchange Support
variable {L : ℕ} {he : Even (L+3)} {Y Ω : Finset (Site L)} {ρ β c R t : ℝ} {n : ℕ}



namespace Range
local notation "p₀" => schedule q y ρ
local notation "r₀" => exp (-ρ)
variable (h : Range Y q y ρ β c)
include h



theorem feasible (he : Even (L+3)) : Feasible he Y p₀ r₀ β c where
  weight := h.scale_bound
  base := h.bpos.le
  cap := h.weighted_floor
  positive := by rw [pace];exact exp_pos _
  rate := h.budget
  memory := h.memory
  one := Nat.le_trans (by decide) h.q2
  tail := h.tail
  depth_cost := h.price_next
  decay := h.rapid
  short := exp_pos _
  width := h.flash_width
  support := fun _ hn => h.support_cost hn
  short_cost := fun _ hn => h.flash_cost hn
  length := fun n hn => h.long (Halo.grow_mono Y (by change n < q at hn;omega))
  merge := fun n hn _ ht => h.merge_bound he hn ht
  diagonal := fun n hn _ hr => h.diagonal_bound he hn hr
  step := fun n hn _ hr _ ht => h.step_bound he hn hr ht


end Range
end Hubbard.Electron.Charge
