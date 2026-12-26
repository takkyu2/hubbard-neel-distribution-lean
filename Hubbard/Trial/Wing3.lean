module

public import Hubbard.Contraction
meta import Hubbard.NumWitness
public import XXZ.SheetData.PlaneWingL3
public import XXZ.SheetData.PlaneWingR3

@[expose] public section
noncomputable section

open SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Film

namespace SquareBand.Input.Plane

set_option maxRecDepth 30000
set_option maxHeartbeats 200000000
set_option Elab.async false

noncomputable def left3 : Rows := candidate(196608, L3p3)
theorem left3_eq : L3p3 = left3 := by decide +kernel

noncomputable def right3 : Rows := candidate(13312, packR R3p3)
theorem right3_eq : packR R3p3 = right3 := by decide +kernel

end SquareBand.Input.Plane
