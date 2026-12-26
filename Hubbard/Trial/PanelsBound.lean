module

public import Hubbard.Trial.PanelsDebt0

@[expose] public section
noncomputable section

namespace XY.Square.Dots.Atlas.Singlet

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

-- XXZ.Atlas.Bound
theorem all_costs : Verified (rates codes remainder fees) 0 pageCount :=
  (@Verified.join (rates codes remainder fees) 0 168 145
  (@Verified.join (rates codes remainder fees) 0 72 96
  (@Verified.join (rates codes remainder fees) 0 24 48
  all_costsBlock0
  (@Verified.join (rates codes remainder fees) 24 24 24
  all_costsBlock24
  all_costsBlock48))
  (@Verified.join (rates codes remainder fees) 72 48 48
  (@Verified.join (rates codes remainder fees) 72 24 24
  all_costsBlock72
  all_costsBlock96)
  (@Verified.join (rates codes remainder fees) 120 24 24
  all_costsBlock120
  all_costsBlock144)))
  (@Verified.join (rates codes remainder fees) 168 72 73
  (@Verified.join (rates codes remainder fees) 168 24 48
  all_costsBlock168
  (@Verified.join (rates codes remainder fees) 192 24 24
  all_costsBlock192
  all_costsBlock216))
  (@Verified.join (rates codes remainder fees) 240 48 25
  (@Verified.join (rates codes remainder fees) 240 24 24
  all_costsBlock240
  all_costsBlock264)
  (@Verified.join (rates codes remainder fees) 288 24 1
  all_costsBlock288
  all_costsBlock312))))

end XY.Square.Dots.Atlas.Singlet
