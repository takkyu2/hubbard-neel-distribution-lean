module

public meta import Lean

/-!
Closed integer rows used as intermediate expressions in the planar calculation.
The elaborator outputs a list of literals. Each list is then independently
matched against the original expression by a kernel-checked equality.
-/
@[expose] public section

namespace Hubbard.Witness

open Lean Elab
def squash (bits : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun x y => Nat.lor x (Nat.shiftLeft y bits)) 1

elab "candidate(" b:num ", " t:term ")" : term => do
  let ty := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let x ← instantiateMVars (← Term.elabTermAndSynthesize t (some ty))
  let bits := b.getNat
  if bits == 0 then throwError "use a positive packing width"
  let e := mkApp2 (mkConst ``squash) (mkRawNatLit bits) x
  let .ok w := Lean.Kernel.whnf (← getEnv) {} e
    | throwError "could not compute the checkpoint"
  let .lit (.natVal n) := w | throwError "reduction got stuck at {w.getAppFn}"
  let mask := (1 <<< bits)-1
  let mut u := n
  let mut ys := []
  while u > 1 do
    ys := mkRawNatLit (u &&& mask) :: ys
    u := u >>> bits
  unless u = 1 do throwError "wrong packing width"
  Meta.mkListLit (mkConst ``Nat) ys.reverse

end Hubbard.Witness
