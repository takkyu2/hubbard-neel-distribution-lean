module

public import XXZ.FilmRate
public import Hubbard.Trial.Payment00
public import Hubbard.Trial.Payment01
public import Hubbard.Trial.Payment02
public import Hubbard.Trial.Payment03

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

theorem allowance00 :
    (3129342751/10^10) ≤ -raw table (fun u => diagonal (probIn u)) true
      (actual 2 (centerBit 3) false 0 (pack00.approximate) (pack00.attach)) :=
  boundary_gain (table_ok.prior true).2 (by decide) (by decide)
    crossed00 crossed03 uLen0 qShape00.1 (by rfl)
    pack00 rfl rfl pay00 pay03.1 (by norm_num)

theorem allowance01 :
    (1776985917/10^10) ≤ -raw table (fun u => diagonal (probIn u)) true
      (actual 2 (centerBit 3) false 1 (pack01.approximate) (pack01.attach)) :=
  boundary_gain (table_ok.prior true).2 (by decide) (by decide)
    crossed01 crossed03 uLen0 qShape01.1 (by rfl)
    pack01 rfl rfl pay01 pay03.2.1 (by norm_num)

theorem allowance02 :
    (1776556084/10^10) ≤ -raw table (fun u => diagonal (probIn u)) true
      (actual 2 (centerBit 3) false 2 (pack02.approximate) (pack02.attach)) :=
  boundary_gain (table_ok.prior true).2 (by decide) (by decide)
    crossed02 crossed03 uLen0 qShape02.1 (by rfl)
    pack02 rfl rfl pay02 pay03.2.2 (by norm_num)

end SquareBand.Input.Plane
