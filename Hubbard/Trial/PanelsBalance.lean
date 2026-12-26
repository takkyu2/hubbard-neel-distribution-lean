module

public import Hubbard.Trial.PanelsCosts
public import Hubbard.Trial.PanelsInvoice
public import Hubbard.Trial.PanelsTogether

@[expose] public section
noncomputable section

namespace XY.Square.Dots.Atlas.Singlet

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

-- XXZ.Atlas.Balance
noncomputable def signed : Pages :=
  balance 16777216 (spread invoice) revenue constantTerm energy remainder

end XY.Square.Dots.Atlas.Singlet
