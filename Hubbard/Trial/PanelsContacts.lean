module

public import Hubbard.Trial.PanelsContact0
public import Hubbard.Trial.PanelsContact1392
public import Hubbard.Trial.PanelsContact2016
public import Hubbard.Trial.PanelsContact2592
public import Hubbard.Trial.PanelsContact720

@[expose] public section
noncomputable section

namespace XY.Square.Dots.Atlas.Singlet

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

-- XXZ.Atlas.Contacts
noncomputable def allLines := (join (join (join (join (join sumContact0 (join sumContact48 sumContact96)) (join (join sumContact144 sumContact192) (join sumContact240 sumContact288))) (join (join (join sumContact336 sumContact384) (join sumContact432 sumContact480)) (join (join sumContact528 sumContact576) (join sumContact624 sumContact672)))) (join (join (join (join sumContact720 sumContact768) (join sumContact816 sumContact864)) (join (join sumContact912 sumContact960) (join sumContact1008 sumContact1056))) (join (join (join sumContact1104 sumContact1152) (join sumContact1200 sumContact1248)) (join (join sumContact1296 sumContact1344) (join sumContact1392 sumContact1440))))) (join (join (join (join (join sumContact1488 sumContact1536) (join sumContact1584 sumContact1632)) (join (join sumContact1680 sumContact1728) (join sumContact1776 sumContact1824))) (join (join (join sumContact1872 sumContact1920) (join sumContact1968 sumContact2016)) (join (join sumContact2064 sumContact2112) (join sumContact2160 sumContact2208)))) (join (join (join (join sumContact2256 sumContact2304) (join sumContact2352 sumContact2400)) (join (join sumContact2448 sumContact2496) (join sumContact2544 sumContact2592))) (join (join (join sumContact2640 sumContact2688) (join sumContact2736 sumContact2784)) (join (join sumContact2832 sumContact2880) (join sumContact2928 sumContact2976))))))

theorem lines_ok : Earns codes pageCount allLines :=
  (Earns.add (Earns.add (Earns.add (Earns.add (Earns.add okContact0
  (Earns.add okContact48
  okContact96))
  (Earns.add (Earns.add okContact144
  okContact192)
  (Earns.add okContact240
  okContact288)))
  (Earns.add (Earns.add (Earns.add okContact336
  okContact384)
  (Earns.add okContact432
  okContact480))
  (Earns.add (Earns.add okContact528
  okContact576)
  (Earns.add okContact624
  okContact672))))
  (Earns.add (Earns.add (Earns.add (Earns.add okContact720
  okContact768)
  (Earns.add okContact816
  okContact864))
  (Earns.add (Earns.add okContact912
  okContact960)
  (Earns.add okContact1008
  okContact1056)))
  (Earns.add (Earns.add (Earns.add okContact1104
  okContact1152)
  (Earns.add okContact1200
  okContact1248))
  (Earns.add (Earns.add okContact1296
  okContact1344)
  (Earns.add okContact1392
  okContact1440)))))
  (Earns.add (Earns.add (Earns.add (Earns.add (Earns.add okContact1488
  okContact1536)
  (Earns.add okContact1584
  okContact1632))
  (Earns.add (Earns.add okContact1680
  okContact1728)
  (Earns.add okContact1776
  okContact1824)))
  (Earns.add (Earns.add (Earns.add okContact1872
  okContact1920)
  (Earns.add okContact1968
  okContact2016))
  (Earns.add (Earns.add okContact2064
  okContact2112)
  (Earns.add okContact2160
  okContact2208))))
  (Earns.add (Earns.add (Earns.add (Earns.add okContact2256
  okContact2304)
  (Earns.add okContact2352
  okContact2400))
  (Earns.add (Earns.add okContact2448
  okContact2496)
  (Earns.add okContact2544
  okContact2592)))
  (Earns.add (Earns.add (Earns.add okContact2640
  okContact2688)
  (Earns.add okContact2736
  okContact2784))
  (Earns.add (Earns.add okContact2832
  okContact2880)
  (Earns.add okContact2928
  okContact2976))))))

end XY.Square.Dots.Atlas.Singlet
