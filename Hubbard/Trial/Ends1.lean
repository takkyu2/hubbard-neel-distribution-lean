module

public import XXZ.FilmRate
public import Hubbard.Trial.Payment10
public import Hubbard.Trial.Payment11
public import Hubbard.Trial.Payment12
public import Hubbard.Trial.Payment13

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

theorem allowance10 :
    (3129689801/10^10) ≤ -raw table (fun u => diagonal (probIn u)) true
      (actual 2 (centerBit 3) true 0 (pack10.approximate) (pack10.attach)) :=
  boundary_gain (table_ok.prior true).2 (by decide) (by decide)
    crossed10 crossed13 uLen1 qShape10.1 (by rfl)
    pack10 rfl rfl pay10 pay13.1 (by norm_num)

theorem allowance11 :
    (1778492241/10^10) ≤ -raw table (fun u => diagonal (probIn u)) true
      (actual 2 (centerBit 3) true 1 (pack11.approximate) (pack11.attach)) :=
  boundary_gain (table_ok.prior true).2 (by decide) (by decide)
    crossed11 crossed13 uLen1 qShape11.1 (by rfl)
    pack11 rfl rfl pay11 pay13.2.1 (by norm_num)

theorem allowance12 :
    (1778063466/10^10) ≤ -raw table (fun u => diagonal (probIn u)) true
      (actual 2 (centerBit 3) true 2 (pack12.approximate) (pack12.attach)) :=
  boundary_gain (table_ok.prior true).2 (by decide) (by decide)
    crossed12 crossed13 uLen1 qShape12.1 (by rfl)
    pack12 rfl rfl pay12 pay13.2.2 (by norm_num)

end SquareBand.Input.Plane
