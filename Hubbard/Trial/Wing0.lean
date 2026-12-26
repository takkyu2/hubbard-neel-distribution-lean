module

public import Hubbard.Contraction
meta import Hubbard.NumWitness
public import XXZ.SheetData.PlaneWingL0
public import XXZ.SheetData.PlaneWingR0

@[expose] public section
noncomputable section

open SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Film

namespace SquareBand.Input.Plane

set_option maxRecDepth 30000
set_option maxHeartbeats 200000000
set_option Elab.async false

noncomputable def left0 : Rows := candidate(196608, L0p3)
theorem left0_eq : L0p3 = left0 := by decide +kernel

noncomputable def right0 : Rows := candidate(13312, packR R0p3)
theorem right0_eq : packR R0p3 = right0 := by decide +kernel

end SquareBand.Input.Plane
