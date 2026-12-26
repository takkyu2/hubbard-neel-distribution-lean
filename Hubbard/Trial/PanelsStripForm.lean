module

public import Hubbard.Trial.PanelsStripBand0By0

@[expose] public section
noncomputable section

namespace XY.Square.Dots.Atlas.Singlet

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

-- XXZ.Atlas.StripForm
noncomputable def StripR4to6 := StripBand160 ++ StripBand128
theorem okStripR4to6 : Good Strip StripR4to6 := Good.join okStripBand160 okStripBand128
noncomputable def StripR4to6Square := forms StripBand160By160 StripBand160By128 StripBand128By128
theorem okStripR4to6Square : Cross codes pageCount Strip StripR4to6 StripR4to6 StripR4to6Square :=
  square_join certStrip okStripBand160 okStripBand128 okStripBand160By160 okStripBand160By128 okStripBand128By128

noncomputable def StripR4to6MeetStripBand96 := join StripBand160By96 StripBand128By96
theorem okStripR4to6MeetStripBand96 : Cross codes pageCount Strip StripR4to6 StripBand96 StripR4to6MeetStripBand96 :=
  Cross.stack okStripBand160By96 okStripBand128By96

noncomputable def StripR3to6 := StripR4to6 ++ StripBand96
theorem okStripR3to6 : Good Strip StripR3to6 := Good.join okStripR4to6 okStripBand96
noncomputable def StripR3to6Square := forms StripR4to6Square StripR4to6MeetStripBand96 StripBand96By96
theorem okStripR3to6Square : Cross codes pageCount Strip StripR3to6 StripR3to6 StripR3to6Square :=
  square_join certStrip okStripR4to6 okStripBand96 okStripR4to6Square okStripR4to6MeetStripBand96 okStripBand96By96

noncomputable def StripR1to3 := StripBand64 ++ StripBand32
theorem okStripR1to3 : Good Strip StripR1to3 := Good.join okStripBand64 okStripBand32
noncomputable def StripR1to3Square := forms StripBand64By64 StripBand64By32 StripBand32By32
theorem okStripR1to3Square : Cross codes pageCount Strip StripR1to3 StripR1to3 StripR1to3Square :=
  square_join certStrip okStripBand64 okStripBand32 okStripBand64By64 okStripBand64By32 okStripBand32By32

noncomputable def StripR1to3MeetStripBand0 := join StripBand64By0 StripBand32By0
theorem okStripR1to3MeetStripBand0 : Cross codes pageCount Strip StripR1to3 StripBand0 StripR1to3MeetStripBand0 :=
  Cross.stack okStripBand64By0 okStripBand32By0

noncomputable def StripR0to3 := StripR1to3 ++ StripBand0
theorem okStripR0to3 : Good Strip StripR0to3 := Good.join okStripR1to3 okStripBand0
noncomputable def StripR0to3Square := forms StripR1to3Square StripR1to3MeetStripBand0 StripBand0By0
theorem okStripR0to3Square : Cross codes pageCount Strip StripR0to3 StripR0to3 StripR0to3Square :=
  square_join certStrip okStripR1to3 okStripBand0 okStripR1to3Square okStripR1to3MeetStripBand0 okStripBand0By0

noncomputable def StripBand160MeetStripR1to3 := join StripBand160By64 StripBand160By32
theorem okStripBand160MeetStripR1to3 : Cross codes pageCount Strip StripBand160 StripR1to3 StripBand160MeetStripR1to3 :=
  Cross.attach okStripBand160By64 okStripBand160By32

noncomputable def StripBand128MeetStripR1to3 := join StripBand128By64 StripBand128By32
theorem okStripBand128MeetStripR1to3 : Cross codes pageCount Strip StripBand128 StripR1to3 StripBand128MeetStripR1to3 :=
  Cross.attach okStripBand128By64 okStripBand128By32

noncomputable def StripR4to6MeetStripR1to3 := join StripBand160MeetStripR1to3 StripBand128MeetStripR1to3
theorem okStripR4to6MeetStripR1to3 : Cross codes pageCount Strip StripR4to6 StripR1to3 StripR4to6MeetStripR1to3 :=
  Cross.stack okStripBand160MeetStripR1to3 okStripBand128MeetStripR1to3

noncomputable def StripR4to6MeetStripBand0 := join StripBand160By0 StripBand128By0
theorem okStripR4to6MeetStripBand0 : Cross codes pageCount Strip StripR4to6 StripBand0 StripR4to6MeetStripBand0 :=
  Cross.stack okStripBand160By0 okStripBand128By0

noncomputable def StripR4to6MeetStripR0to3 := join StripR4to6MeetStripR1to3 StripR4to6MeetStripBand0
theorem okStripR4to6MeetStripR0to3 : Cross codes pageCount Strip StripR4to6 StripR0to3 StripR4to6MeetStripR0to3 :=
  Cross.attach okStripR4to6MeetStripR1to3 okStripR4to6MeetStripBand0

noncomputable def StripBand96MeetStripR1to3 := join StripBand96By64 StripBand96By32
theorem okStripBand96MeetStripR1to3 : Cross codes pageCount Strip StripBand96 StripR1to3 StripBand96MeetStripR1to3 :=
  Cross.attach okStripBand96By64 okStripBand96By32

noncomputable def StripBand96MeetStripR0to3 := join StripBand96MeetStripR1to3 StripBand96By0
theorem okStripBand96MeetStripR0to3 : Cross codes pageCount Strip StripBand96 StripR0to3 StripBand96MeetStripR0to3 :=
  Cross.attach okStripBand96MeetStripR1to3 okStripBand96By0

noncomputable def StripR3to6MeetStripR0to3 := join StripR4to6MeetStripR0to3 StripBand96MeetStripR0to3
theorem okStripR3to6MeetStripR0to3 : Cross codes pageCount Strip StripR3to6 StripR0to3 StripR3to6MeetStripR0to3 :=
  Cross.stack okStripR4to6MeetStripR0to3 okStripBand96MeetStripR0to3

noncomputable def StripR0to6 := StripR3to6 ++ StripR0to3
theorem okStripR0to6 : Good Strip StripR0to6 := Good.join okStripR3to6 okStripR0to3
noncomputable def StripR0to6Square := forms StripR3to6Square StripR3to6MeetStripR0to3 StripR0to3Square
theorem okStripR0to6Square : Cross codes pageCount Strip StripR0to6 StripR0to6 StripR0to6Square :=
  square_join certStrip okStripR3to6 okStripR0to3 okStripR3to6Square okStripR3to6MeetStripR0to3 okStripR0to3Square

noncomputable def gainStrip := StripR0to6Square
theorem earnsStrip : Earns codes pageCount gainStrip := square_done certStrip okStripR0to6 okStripR0to6Square

end XY.Square.Dots.Atlas.Singlet
