module

public import Hubbard.Contraction
meta import Hubbard.NumWitness
public import XXZ.SheetData.PlaneWingL1
public import XXZ.SheetData.PlaneWingR1

@[expose] public section
noncomputable section

open SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Film

namespace SquareBand.Input.Plane

set_option maxRecDepth 30000
set_option maxHeartbeats 200000000
set_option Elab.async false

noncomputable def left1 : Rows := candidate(196608, L1p3)
theorem left1_eq : L1p3 = left1 := by decide +kernel

noncomputable def right1 : Rows := candidate(13312, packR R1p3)
theorem right1_eq : packR R1p3 = right1 := by decide +kernel

end SquareBand.Input.Plane
