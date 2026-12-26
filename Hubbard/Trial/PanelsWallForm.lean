module

public import Hubbard.Trial.PanelsWallBand0By0

@[expose] public section
noncomputable section

namespace XY.Square.Dots.Atlas.Singlet

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

-- XXZ.Atlas.WallForm
noncomputable def WallR1to3 := WallBand64 ++ WallBand32
theorem okWallR1to3 : Good Wall WallR1to3 := Good.join okWallBand64 okWallBand32
noncomputable def WallR1to3Square := forms WallBand64By64 WallBand64By32 WallBand32By32
theorem okWallR1to3Square : Cross codes pageCount Wall WallR1to3 WallR1to3 WallR1to3Square :=
  square_join certWall okWallBand64 okWallBand32 okWallBand64By64 okWallBand64By32 okWallBand32By32

noncomputable def WallR1to3MeetWallBand0 := join WallBand64By0 WallBand32By0
theorem okWallR1to3MeetWallBand0 : Cross codes pageCount Wall WallR1to3 WallBand0 WallR1to3MeetWallBand0 :=
  Cross.stack okWallBand64By0 okWallBand32By0

noncomputable def WallR0to3 := WallR1to3 ++ WallBand0
theorem okWallR0to3 : Good Wall WallR0to3 := Good.join okWallR1to3 okWallBand0
noncomputable def WallR0to3Square := forms WallR1to3Square WallR1to3MeetWallBand0 WallBand0By0
theorem okWallR0to3Square : Cross codes pageCount Wall WallR0to3 WallR0to3 WallR0to3Square :=
  square_join certWall okWallR1to3 okWallBand0 okWallR1to3Square okWallR1to3MeetWallBand0 okWallBand0By0

noncomputable def gainWall := WallR0to3Square
theorem earnsWall : Earns codes pageCount gainWall := square_done certWall okWallR0to3 okWallR0to3Square

end XY.Square.Dots.Atlas.Singlet
