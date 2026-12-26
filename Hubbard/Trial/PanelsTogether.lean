module

public import Hubbard.Trial.PanelsContacts
public import Hubbard.Trial.PanelsStripForm
public import Hubbard.Trial.PanelsVectorForm
public import Hubbard.Trial.PanelsWallForm
public import XXZ.Atlas.ScalarForm

@[expose] public section
noncomputable section

namespace XY.Square.Dots.Atlas.Singlet

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

-- XXZ.Atlas.Together
noncomputable def revenue := (join (join gainScalar gainVector) (join gainWall (join gainStrip allLines)))

theorem revenue_ok : Earns codes pageCount revenue :=
  (Earns.add (Earns.add earnsScalar
  earnsVector)
  (Earns.add earnsWall
  (Earns.add earnsStrip
  lines_ok)))

end XY.Square.Dots.Atlas.Singlet
