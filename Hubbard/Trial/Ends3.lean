module

public import XXZ.FilmRate
public import Hubbard.Trial.Payment30
public import Hubbard.Trial.Payment31
public import Hubbard.Trial.Payment32
public import Hubbard.Trial.Payment33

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

theorem allowance30 :
    (3129702663/10^10) ≤ -raw table (fun u => diagonal (probIn u)) false
      (actual 2 (centerBit 3) true 0 (pack30.approximate) (pack30.attach)) :=
  boundary_gain (table_ok.prior false).2 (by decide) (by decide)
    crossed30 crossed33 uLen3 qShape30.1 (by rfl)
    pack30 rfl rfl pay30 pay33.1 (by norm_num)

theorem allowance31 :
    (1778496289/10^10) ≤ -raw table (fun u => diagonal (probIn u)) false
      (actual 2 (centerBit 3) true 1 (pack31.approximate) (pack31.attach)) :=
  boundary_gain (table_ok.prior false).2 (by decide) (by decide)
    crossed31 crossed33 uLen3 qShape31.1 (by rfl)
    pack31 rfl rfl pay31 pay33.2.1 (by norm_num)

theorem allowance32 :
    (1778067489/10^10) ≤ -raw table (fun u => diagonal (probIn u)) false
      (actual 2 (centerBit 3) true 2 (pack32.approximate) (pack32.attach)) :=
  boundary_gain (table_ok.prior false).2 (by decide) (by decide)
    crossed32 crossed33 uLen3 qShape32.1 (by rfl)
    pack32 rfl rfl pay32 pay33.2.2 (by norm_num)

end SquareBand.Input.Plane
