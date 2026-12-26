module

public import XXZ.FilmGains
public import XXZ.SheetData.PlaneBulk0
public import XXZ.SheetData.PlaneBulk1
public import Hubbard.Trial.Ends0
public import Hubbard.Trial.Ends1
public import Hubbard.Trial.Ends2
public import Hubbard.Trial.Ends3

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

def minimums : Gains 2 where
  across s a _ := if s then
    (if a = 0 then ((6260295462/10^10)) else
      if a = 1 then ((3546904630/10^10)) else ((3546043554/10^10))) else
    (if a = 0 then ((6260296470/10^10)) else
      if a = 1 then ((3546906481/10^10)) else ((3546045020/10^10)))
  along s a i := if s then
    (if a = 0 then (if i = 0 then (6269897691/10^10) else (6268561640/10^10)) else
      if a = 1 then (if i = 0 then (3559082277/10^10) else (3560773962/10^10)) else (if i = 0 then (3558222142/10^10) else (3559914491/10^10))) else
    (if a = 0 then (if i = 0 then (6270717268/10^10) else (6268932276/10^10)) else
      if a = 1 then (if i = 0 then (3561318013/10^10) else (3561392131/10^10)) else (if i = 0 then (3560458143/10^10) else (3560532876/10^10)))
  outer s a b := if s then
    (if a = 0 then (if b then (3129689801/10^10) else (3129342751/10^10)) else
      if a = 1 then (if b then (1778492241/10^10) else (1776985917/10^10)) else (if b then (1778063466/10^10) else (1776556084/10^10))) else
    (if a = 0 then (if b then (3129702663/10^10) else (3129343692/10^10)) else
      if a = 1 then (if b then (1778496289/10^10) else (1776984967/10^10)) else (if b then (1778067489/10^10) else (1776557174/10^10)))

theorem scores_ok : Audit table (fun b => diagonal (probIn b)) (centerBit 3) plates minimums := by
  constructor
  · intro s a i
    cases s <;> fin_cases a <;> fin_cases i
    · exact bondv000
    · exact bondv010
    · exact bondv020
    · exact bondv100
    · exact bondv110
    · exact bondv120
  · intro s a i
    cases s <;> fin_cases a <;> fin_cases i
    · exact bondh000
    · exact bondh001
    · exact bondh010
    · exact bondh011
    · exact bondh020
    · exact bondh021
    · exact bondh100
    · exact bondh101
    · exact bondh110
    · exact bondh111
    · exact bondh120
    · exact bondh121
  · intro s a i
    cases s <;> fin_cases a <;> cases i
    · exact allowance20
    · exact allowance30
    · exact allowance21
    · exact allowance31
    · exact allowance22
    · exact allowance32
    · exact allowance00
    · exact allowance10
    · exact allowance01
    · exact allowance11
    · exact allowance02
    · exact allowance12

theorem line {t K : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ K) :
    4*t*(177774342/10^9) + 2*K*(156614924/10^9) ≤ XY.Square.pressure t K (2*K) - K/2 := by
  apply scores_ok.pressure table_ok ht hk
  all_goals
    norm_num [Gains.total,Gains.amount,minimums,Span,Fin.sum_univ_succ,Fintype.sum_bool,
      debit,amp,kept,tol]

end SquareBand.Input.Plane
