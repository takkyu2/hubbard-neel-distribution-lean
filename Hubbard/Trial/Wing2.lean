module

public import Hubbard.Contraction
meta import Hubbard.NumWitness
public import XXZ.SheetData.PlaneWingL2
public import XXZ.SheetData.PlaneWingR2

@[expose] public section
noncomputable section

open SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Film

namespace SquareBand.Input.Plane

set_option maxRecDepth 30000
set_option maxHeartbeats 200000000
set_option Elab.async false

noncomputable def left2 : Rows := candidate(196608, L2p3)
theorem left2_eq : L2p3 = left2 := by decide +kernel

noncomputable def right2 : Rows := candidate(13312, packR R2p3)
theorem right2_eq : packR R2p3 = right2 := by decide +kernel

end SquareBand.Input.Plane
