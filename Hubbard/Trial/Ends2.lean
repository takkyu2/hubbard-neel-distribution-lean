module

public import XXZ.FilmRate
public import Hubbard.Trial.Payment20
public import Hubbard.Trial.Payment21
public import Hubbard.Trial.Payment22
public import Hubbard.Trial.Payment23

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Plane

open SquareBand.Film
set_option exponentiation.threshold 1024

theorem allowance20 :
    (3129343692/10^10) ≤ -raw table (fun u => diagonal (probIn u)) false
      (actual 2 (centerBit 3) false 0 (pack20.approximate) (pack20.attach)) :=
  boundary_gain (table_ok.prior false).2 (by decide) (by decide)
    crossed20 crossed23 uLen2 qShape20.1 (by rfl)
    pack20 rfl rfl pay20 pay23.1 (by norm_num)

theorem allowance21 :
    (1776984967/10^10) ≤ -raw table (fun u => diagonal (probIn u)) false
      (actual 2 (centerBit 3) false 1 (pack21.approximate) (pack21.attach)) :=
  boundary_gain (table_ok.prior false).2 (by decide) (by decide)
    crossed21 crossed23 uLen2 qShape21.1 (by rfl)
    pack21 rfl rfl pay21 pay23.2.1 (by norm_num)

theorem allowance22 :
    (1776557174/10^10) ≤ -raw table (fun u => diagonal (probIn u)) false
      (actual 2 (centerBit 3) false 2 (pack22.approximate) (pack22.attach)) :=
  boundary_gain (table_ok.prior false).2 (by decide) (by decide)
    crossed22 crossed23 uLen2 qShape22.1 (by rfl)
    pack22 rfl rfl pay22 pay23.2.2 (by norm_num)

end SquareBand.Input.Plane
