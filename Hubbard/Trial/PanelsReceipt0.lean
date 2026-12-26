module

public import Hubbard.Trial.PanelsBalance
public import Hubbard.Trial.PanelsFirst0Step1

@[expose] public section
noncomputable section

namespace XY.Square.Dots.Atlas.Singlet

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

-- XXZ.Atlas.Receipt0
theorem balancedLine0 : Verified (closed ∘ signed) 0 1 :=
  first (stitch (stitch first0Sum0 first0Sum1 first0Sum2) (merge first0Sum3 (merge first0Sum4 first0Sum5)) (stitch first0Sum6 first0Sum7 first0Sum8))
    (stitch (stitch first0Sum9 (merge first0Sum10 first0Sum11) first0Sum12) (merge (merge (merge first0Sum13 first0Sum14) (merge first0Sum15 first0Sum16)) (merge (merge first0Sum17 (merge first0Sum18 first0Sum19)) (merge first0Sum20 first0Sum21))) (stitch (stitch first0Sum22 first0Sum23 first0Sum24) (merge first0Sum25 first0Sum26) (stitch first0Sum27 first0Sum28 first0Sum29))) (by decide +kernel)

theorem balancedLine1 : Verified (closed ∘ signed) 1 1 :=
  first (stitch (stitch first1Sum0 first1Sum1 first1Sum2) (merge first1Sum3 first1Sum4) first1Sum5)
    (stitch (stitch (stitch first1Sum6 first1Sum7 first1Sum8) (merge (merge first1Sum9 first1Sum10) first1Sum11) first1Sum12) (merge (merge (merge first1Sum13 first1Sum14) (merge first1Sum15 first1Sum16)) (merge (merge first1Sum17 first1Sum18) first1Sum19)) first1Sum20) (by decide +kernel)

theorem balancedLine2 : Verified (closed ∘ signed) 2 1 :=
  first (stitch (stitch first2Sum0 first2Sum1 first2Sum2) first2Sum3 first2Sum4)
    (stitch (stitch first2Sum5 (merge first2Sum6 first2Sum7) first2Sum8) (merge (merge (merge first2Sum9 first2Sum10) (merge first2Sum11 first2Sum12)) (merge first2Sum13 first2Sum14)) first2Sum15) (by decide +kernel)

theorem balancedLine3 : Verified (closed ∘ signed) 3 1 := scanned (by decide +kernel)

theorem balancedLine4 : Verified (closed ∘ signed) 4 1 := scanned (by decide +kernel)

theorem balancedLine5 : Verified (closed ∘ signed) 5 1 := scanned (by decide +kernel)

theorem balancedLine6 : Verified (closed ∘ signed) 6 1 := scanned (by decide +kernel)

theorem balancedLine7 : Verified (closed ∘ signed) 7 1 := scanned (by decide +kernel)

theorem balancedBlock0 : Verified (closed ∘ signed) 0 8 :=
  (@Verified.join (closed ∘ signed) 0 4 4
  (@Verified.join (closed ∘ signed) 0 2 2
  (@Verified.join (closed ∘ signed) 0 1 1
  balancedLine0
  balancedLine1)
  (@Verified.join (closed ∘ signed) 2 1 1
  balancedLine2
  balancedLine3))
  (@Verified.join (closed ∘ signed) 4 2 2
  (@Verified.join (closed ∘ signed) 4 1 1
  balancedLine4
  balancedLine5)
  (@Verified.join (closed ∘ signed) 6 1 1
  balancedLine6
  balancedLine7)))

-- XXZ.Atlas.Receipt8
theorem balancedLine8 : Verified (closed ∘ signed) 8 1 := scanned (by decide +kernel)

theorem balancedLine9 : Verified (closed ∘ signed) 9 1 := scanned (by decide +kernel)

theorem balancedLine10 : Verified (closed ∘ signed) 10 1 := scanned (by decide +kernel)

theorem balancedLine11 : Verified (closed ∘ signed) 11 1 := scanned (by decide +kernel)

theorem balancedLine12 : Verified (closed ∘ signed) 12 1 := scanned (by decide +kernel)

theorem balancedLine13 : Verified (closed ∘ signed) 13 1 := scanned (by decide +kernel)

theorem balancedLine14 : Verified (closed ∘ signed) 14 1 := scanned (by decide +kernel)

theorem balancedLine15 : Verified (closed ∘ signed) 15 1 := scanned (by decide +kernel)

theorem balancedBlock8 : Verified (closed ∘ signed) 8 8 :=
  (@Verified.join (closed ∘ signed) 8 4 4
  (@Verified.join (closed ∘ signed) 8 2 2
  (@Verified.join (closed ∘ signed) 8 1 1
  balancedLine8
  balancedLine9)
  (@Verified.join (closed ∘ signed) 10 1 1
  balancedLine10
  balancedLine11))
  (@Verified.join (closed ∘ signed) 12 2 2
  (@Verified.join (closed ∘ signed) 12 1 1
  balancedLine12
  balancedLine13)
  (@Verified.join (closed ∘ signed) 14 1 1
  balancedLine14
  balancedLine15)))

-- XXZ.Atlas.Receipt16
theorem balancedLine16 : Verified (closed ∘ signed) 16 1 := scanned (by decide +kernel)

theorem balancedLine17 : Verified (closed ∘ signed) 17 1 := scanned (by decide +kernel)

theorem balancedLine18 : Verified (closed ∘ signed) 18 1 := scanned (by decide +kernel)

theorem balancedLine19 : Verified (closed ∘ signed) 19 1 := scanned (by decide +kernel)

theorem balancedLine20 : Verified (closed ∘ signed) 20 1 := scanned (by decide +kernel)

theorem balancedLine21 : Verified (closed ∘ signed) 21 1 := scanned (by decide +kernel)

theorem balancedLine22 : Verified (closed ∘ signed) 22 1 := scanned (by decide +kernel)

theorem balancedLine23 : Verified (closed ∘ signed) 23 1 := scanned (by decide +kernel)

theorem balancedBlock16 : Verified (closed ∘ signed) 16 8 :=
  (@Verified.join (closed ∘ signed) 16 4 4
  (@Verified.join (closed ∘ signed) 16 2 2
  (@Verified.join (closed ∘ signed) 16 1 1
  balancedLine16
  balancedLine17)
  (@Verified.join (closed ∘ signed) 18 1 1
  balancedLine18
  balancedLine19))
  (@Verified.join (closed ∘ signed) 20 2 2
  (@Verified.join (closed ∘ signed) 20 1 1
  balancedLine20
  balancedLine21)
  (@Verified.join (closed ∘ signed) 22 1 1
  balancedLine22
  balancedLine23)))

-- XXZ.Atlas.Receipt24
theorem balancedLine24 : Verified (closed ∘ signed) 24 1 := scanned (by decide +kernel)

theorem balancedLine25 : Verified (closed ∘ signed) 25 1 := scanned (by decide +kernel)

theorem balancedLine26 : Verified (closed ∘ signed) 26 1 := scanned (by decide +kernel)

theorem balancedLine27 : Verified (closed ∘ signed) 27 1 := scanned (by decide +kernel)

theorem balancedLine28 : Verified (closed ∘ signed) 28 1 := scanned (by decide +kernel)

theorem balancedLine29 : Verified (closed ∘ signed) 29 1 := scanned (by decide +kernel)

theorem balancedLine30 : Verified (closed ∘ signed) 30 1 := scanned (by decide +kernel)

theorem balancedLine31 : Verified (closed ∘ signed) 31 1 := scanned (by decide +kernel)

theorem balancedBlock24 : Verified (closed ∘ signed) 24 8 :=
  (@Verified.join (closed ∘ signed) 24 4 4
  (@Verified.join (closed ∘ signed) 24 2 2
  (@Verified.join (closed ∘ signed) 24 1 1
  balancedLine24
  balancedLine25)
  (@Verified.join (closed ∘ signed) 26 1 1
  balancedLine26
  balancedLine27))
  (@Verified.join (closed ∘ signed) 28 2 2
  (@Verified.join (closed ∘ signed) 28 1 1
  balancedLine28
  balancedLine29)
  (@Verified.join (closed ∘ signed) 30 1 1
  balancedLine30
  balancedLine31)))

-- XXZ.Atlas.Receipt32
theorem balancedLine32 : Verified (closed ∘ signed) 32 1 := scanned (by decide +kernel)

theorem balancedLine33 : Verified (closed ∘ signed) 33 1 := scanned (by decide +kernel)

theorem balancedLine34 : Verified (closed ∘ signed) 34 1 := scanned (by decide +kernel)

theorem balancedLine35 : Verified (closed ∘ signed) 35 1 := scanned (by decide +kernel)

theorem balancedLine36 : Verified (closed ∘ signed) 36 1 := scanned (by decide +kernel)

theorem balancedLine37 : Verified (closed ∘ signed) 37 1 := scanned (by decide +kernel)

theorem balancedLine38 : Verified (closed ∘ signed) 38 1 := scanned (by decide +kernel)

theorem balancedLine39 : Verified (closed ∘ signed) 39 1 := scanned (by decide +kernel)

theorem balancedBlock32 : Verified (closed ∘ signed) 32 8 :=
  (@Verified.join (closed ∘ signed) 32 4 4
  (@Verified.join (closed ∘ signed) 32 2 2
  (@Verified.join (closed ∘ signed) 32 1 1
  balancedLine32
  balancedLine33)
  (@Verified.join (closed ∘ signed) 34 1 1
  balancedLine34
  balancedLine35))
  (@Verified.join (closed ∘ signed) 36 2 2
  (@Verified.join (closed ∘ signed) 36 1 1
  balancedLine36
  balancedLine37)
  (@Verified.join (closed ∘ signed) 38 1 1
  balancedLine38
  balancedLine39)))

-- XXZ.Atlas.Receipt40
theorem balancedLine40 : Verified (closed ∘ signed) 40 1 := scanned (by decide +kernel)

theorem balancedLine41 : Verified (closed ∘ signed) 41 1 := scanned (by decide +kernel)

theorem balancedLine42 : Verified (closed ∘ signed) 42 1 := scanned (by decide +kernel)

theorem balancedLine43 : Verified (closed ∘ signed) 43 1 := scanned (by decide +kernel)

theorem balancedLine44 : Verified (closed ∘ signed) 44 1 := scanned (by decide +kernel)

theorem balancedLine45 : Verified (closed ∘ signed) 45 1 := scanned (by decide +kernel)

theorem balancedLine46 : Verified (closed ∘ signed) 46 1 := scanned (by decide +kernel)

theorem balancedLine47 : Verified (closed ∘ signed) 47 1 := scanned (by decide +kernel)

theorem balancedBlock40 : Verified (closed ∘ signed) 40 8 :=
  (@Verified.join (closed ∘ signed) 40 4 4
  (@Verified.join (closed ∘ signed) 40 2 2
  (@Verified.join (closed ∘ signed) 40 1 1
  balancedLine40
  balancedLine41)
  (@Verified.join (closed ∘ signed) 42 1 1
  balancedLine42
  balancedLine43))
  (@Verified.join (closed ∘ signed) 44 2 2
  (@Verified.join (closed ∘ signed) 44 1 1
  balancedLine44
  balancedLine45)
  (@Verified.join (closed ∘ signed) 46 1 1
  balancedLine46
  balancedLine47)))

-- XXZ.Atlas.Receipt48
theorem balancedLine48 : Verified (closed ∘ signed) 48 1 := scanned (by decide +kernel)

theorem balancedLine49 : Verified (closed ∘ signed) 49 1 := scanned (by decide +kernel)

theorem balancedLine50 : Verified (closed ∘ signed) 50 1 := scanned (by decide +kernel)

theorem balancedLine51 : Verified (closed ∘ signed) 51 1 := scanned (by decide +kernel)

theorem balancedLine52 : Verified (closed ∘ signed) 52 1 := scanned (by decide +kernel)

theorem balancedLine53 : Verified (closed ∘ signed) 53 1 := scanned (by decide +kernel)

theorem balancedLine54 : Verified (closed ∘ signed) 54 1 := scanned (by decide +kernel)

theorem balancedLine55 : Verified (closed ∘ signed) 55 1 := scanned (by decide +kernel)

theorem balancedBlock48 : Verified (closed ∘ signed) 48 8 :=
  (@Verified.join (closed ∘ signed) 48 4 4
  (@Verified.join (closed ∘ signed) 48 2 2
  (@Verified.join (closed ∘ signed) 48 1 1
  balancedLine48
  balancedLine49)
  (@Verified.join (closed ∘ signed) 50 1 1
  balancedLine50
  balancedLine51))
  (@Verified.join (closed ∘ signed) 52 2 2
  (@Verified.join (closed ∘ signed) 52 1 1
  balancedLine52
  balancedLine53)
  (@Verified.join (closed ∘ signed) 54 1 1
  balancedLine54
  balancedLine55)))

-- XXZ.Atlas.Receipt56
theorem balancedLine56 : Verified (closed ∘ signed) 56 1 := scanned (by decide +kernel)

theorem balancedLine57 : Verified (closed ∘ signed) 57 1 := scanned (by decide +kernel)

theorem balancedLine58 : Verified (closed ∘ signed) 58 1 := scanned (by decide +kernel)

theorem balancedLine59 : Verified (closed ∘ signed) 59 1 := scanned (by decide +kernel)

theorem balancedLine60 : Verified (closed ∘ signed) 60 1 := scanned (by decide +kernel)

theorem balancedLine61 : Verified (closed ∘ signed) 61 1 := scanned (by decide +kernel)

theorem balancedLine62 : Verified (closed ∘ signed) 62 1 := scanned (by decide +kernel)

theorem balancedLine63 : Verified (closed ∘ signed) 63 1 := scanned (by decide +kernel)

theorem balancedBlock56 : Verified (closed ∘ signed) 56 8 :=
  (@Verified.join (closed ∘ signed) 56 4 4
  (@Verified.join (closed ∘ signed) 56 2 2
  (@Verified.join (closed ∘ signed) 56 1 1
  balancedLine56
  balancedLine57)
  (@Verified.join (closed ∘ signed) 58 1 1
  balancedLine58
  balancedLine59))
  (@Verified.join (closed ∘ signed) 60 2 2
  (@Verified.join (closed ∘ signed) 60 1 1
  balancedLine60
  balancedLine61)
  (@Verified.join (closed ∘ signed) 62 1 1
  balancedLine62
  balancedLine63)))

-- XXZ.Atlas.Receipt64
theorem balancedLine64 : Verified (closed ∘ signed) 64 1 := scanned (by decide +kernel)

theorem balancedLine65 : Verified (closed ∘ signed) 65 1 := scanned (by decide +kernel)

theorem balancedLine66 : Verified (closed ∘ signed) 66 1 := scanned (by decide +kernel)

theorem balancedLine67 : Verified (closed ∘ signed) 67 1 := scanned (by decide +kernel)

theorem balancedLine68 : Verified (closed ∘ signed) 68 1 := scanned (by decide +kernel)

theorem balancedLine69 : Verified (closed ∘ signed) 69 1 := scanned (by decide +kernel)

theorem balancedLine70 : Verified (closed ∘ signed) 70 1 := scanned (by decide +kernel)

theorem balancedLine71 : Verified (closed ∘ signed) 71 1 := scanned (by decide +kernel)

theorem balancedBlock64 : Verified (closed ∘ signed) 64 8 :=
  (@Verified.join (closed ∘ signed) 64 4 4
  (@Verified.join (closed ∘ signed) 64 2 2
  (@Verified.join (closed ∘ signed) 64 1 1
  balancedLine64
  balancedLine65)
  (@Verified.join (closed ∘ signed) 66 1 1
  balancedLine66
  balancedLine67))
  (@Verified.join (closed ∘ signed) 68 2 2
  (@Verified.join (closed ∘ signed) 68 1 1
  balancedLine68
  balancedLine69)
  (@Verified.join (closed ∘ signed) 70 1 1
  balancedLine70
  balancedLine71)))

-- XXZ.Atlas.Receipt72
theorem balancedLine72 : Verified (closed ∘ signed) 72 1 := scanned (by decide +kernel)

theorem balancedLine73 : Verified (closed ∘ signed) 73 1 := scanned (by decide +kernel)

theorem balancedLine74 : Verified (closed ∘ signed) 74 1 := scanned (by decide +kernel)

theorem balancedLine75 : Verified (closed ∘ signed) 75 1 := scanned (by decide +kernel)

theorem balancedLine76 : Verified (closed ∘ signed) 76 1 := scanned (by decide +kernel)

theorem balancedLine77 : Verified (closed ∘ signed) 77 1 := scanned (by decide +kernel)

theorem balancedLine78 : Verified (closed ∘ signed) 78 1 := scanned (by decide +kernel)

theorem balancedLine79 : Verified (closed ∘ signed) 79 1 := scanned (by decide +kernel)

theorem balancedBlock72 : Verified (closed ∘ signed) 72 8 :=
  (@Verified.join (closed ∘ signed) 72 4 4
  (@Verified.join (closed ∘ signed) 72 2 2
  (@Verified.join (closed ∘ signed) 72 1 1
  balancedLine72
  balancedLine73)
  (@Verified.join (closed ∘ signed) 74 1 1
  balancedLine74
  balancedLine75))
  (@Verified.join (closed ∘ signed) 76 2 2
  (@Verified.join (closed ∘ signed) 76 1 1
  balancedLine76
  balancedLine77)
  (@Verified.join (closed ∘ signed) 78 1 1
  balancedLine78
  balancedLine79)))

-- XXZ.Atlas.Receipt80
theorem balancedLine80 : Verified (closed ∘ signed) 80 1 := scanned (by decide +kernel)

theorem balancedLine81 : Verified (closed ∘ signed) 81 1 := scanned (by decide +kernel)

theorem balancedLine82 : Verified (closed ∘ signed) 82 1 := scanned (by decide +kernel)

theorem balancedLine83 : Verified (closed ∘ signed) 83 1 := scanned (by decide +kernel)

theorem balancedLine84 : Verified (closed ∘ signed) 84 1 := scanned (by decide +kernel)

theorem balancedLine85 : Verified (closed ∘ signed) 85 1 := scanned (by decide +kernel)

theorem balancedLine86 : Verified (closed ∘ signed) 86 1 := scanned (by decide +kernel)

theorem balancedLine87 : Verified (closed ∘ signed) 87 1 := scanned (by decide +kernel)

theorem balancedBlock80 : Verified (closed ∘ signed) 80 8 :=
  (@Verified.join (closed ∘ signed) 80 4 4
  (@Verified.join (closed ∘ signed) 80 2 2
  (@Verified.join (closed ∘ signed) 80 1 1
  balancedLine80
  balancedLine81)
  (@Verified.join (closed ∘ signed) 82 1 1
  balancedLine82
  balancedLine83))
  (@Verified.join (closed ∘ signed) 84 2 2
  (@Verified.join (closed ∘ signed) 84 1 1
  balancedLine84
  balancedLine85)
  (@Verified.join (closed ∘ signed) 86 1 1
  balancedLine86
  balancedLine87)))

-- XXZ.Atlas.Receipt88
theorem balancedLine88 : Verified (closed ∘ signed) 88 1 := scanned (by decide +kernel)

theorem balancedLine89 : Verified (closed ∘ signed) 89 1 := scanned (by decide +kernel)

theorem balancedLine90 : Verified (closed ∘ signed) 90 1 := scanned (by decide +kernel)

theorem balancedLine91 : Verified (closed ∘ signed) 91 1 := scanned (by decide +kernel)

theorem balancedLine92 : Verified (closed ∘ signed) 92 1 := scanned (by decide +kernel)

theorem balancedLine93 : Verified (closed ∘ signed) 93 1 := scanned (by decide +kernel)

theorem balancedLine94 : Verified (closed ∘ signed) 94 1 := scanned (by decide +kernel)

theorem balancedLine95 : Verified (closed ∘ signed) 95 1 := scanned (by decide +kernel)

theorem balancedBlock88 : Verified (closed ∘ signed) 88 8 :=
  (@Verified.join (closed ∘ signed) 88 4 4
  (@Verified.join (closed ∘ signed) 88 2 2
  (@Verified.join (closed ∘ signed) 88 1 1
  balancedLine88
  balancedLine89)
  (@Verified.join (closed ∘ signed) 90 1 1
  balancedLine90
  balancedLine91))
  (@Verified.join (closed ∘ signed) 92 2 2
  (@Verified.join (closed ∘ signed) 92 1 1
  balancedLine92
  balancedLine93)
  (@Verified.join (closed ∘ signed) 94 1 1
  balancedLine94
  balancedLine95)))

-- XXZ.Atlas.Receipt96
theorem balancedLine96 : Verified (closed ∘ signed) 96 1 := scanned (by decide +kernel)

theorem balancedLine97 : Verified (closed ∘ signed) 97 1 := scanned (by decide +kernel)

theorem balancedLine98 : Verified (closed ∘ signed) 98 1 := scanned (by decide +kernel)

theorem balancedLine99 : Verified (closed ∘ signed) 99 1 := scanned (by decide +kernel)

theorem balancedLine100 : Verified (closed ∘ signed) 100 1 := scanned (by decide +kernel)

theorem balancedLine101 : Verified (closed ∘ signed) 101 1 := scanned (by decide +kernel)

theorem balancedLine102 : Verified (closed ∘ signed) 102 1 := scanned (by decide +kernel)

theorem balancedLine103 : Verified (closed ∘ signed) 103 1 := scanned (by decide +kernel)

theorem balancedBlock96 : Verified (closed ∘ signed) 96 8 :=
  (@Verified.join (closed ∘ signed) 96 4 4
  (@Verified.join (closed ∘ signed) 96 2 2
  (@Verified.join (closed ∘ signed) 96 1 1
  balancedLine96
  balancedLine97)
  (@Verified.join (closed ∘ signed) 98 1 1
  balancedLine98
  balancedLine99))
  (@Verified.join (closed ∘ signed) 100 2 2
  (@Verified.join (closed ∘ signed) 100 1 1
  balancedLine100
  balancedLine101)
  (@Verified.join (closed ∘ signed) 102 1 1
  balancedLine102
  balancedLine103)))

-- XXZ.Atlas.Receipt104
theorem balancedLine104 : Verified (closed ∘ signed) 104 1 := scanned (by decide +kernel)

theorem balancedLine105 : Verified (closed ∘ signed) 105 1 := scanned (by decide +kernel)

theorem balancedLine106 : Verified (closed ∘ signed) 106 1 := scanned (by decide +kernel)

theorem balancedLine107 : Verified (closed ∘ signed) 107 1 := scanned (by decide +kernel)

theorem balancedLine108 : Verified (closed ∘ signed) 108 1 := scanned (by decide +kernel)

theorem balancedLine109 : Verified (closed ∘ signed) 109 1 := scanned (by decide +kernel)

theorem balancedLine110 : Verified (closed ∘ signed) 110 1 := scanned (by decide +kernel)

theorem balancedLine111 : Verified (closed ∘ signed) 111 1 := scanned (by decide +kernel)

theorem balancedBlock104 : Verified (closed ∘ signed) 104 8 :=
  (@Verified.join (closed ∘ signed) 104 4 4
  (@Verified.join (closed ∘ signed) 104 2 2
  (@Verified.join (closed ∘ signed) 104 1 1
  balancedLine104
  balancedLine105)
  (@Verified.join (closed ∘ signed) 106 1 1
  balancedLine106
  balancedLine107))
  (@Verified.join (closed ∘ signed) 108 2 2
  (@Verified.join (closed ∘ signed) 108 1 1
  balancedLine108
  balancedLine109)
  (@Verified.join (closed ∘ signed) 110 1 1
  balancedLine110
  balancedLine111)))

-- XXZ.Atlas.Receipt112
theorem balancedLine112 : Verified (closed ∘ signed) 112 1 := scanned (by decide +kernel)

theorem balancedLine113 : Verified (closed ∘ signed) 113 1 := scanned (by decide +kernel)

theorem balancedLine114 : Verified (closed ∘ signed) 114 1 := scanned (by decide +kernel)

theorem balancedLine115 : Verified (closed ∘ signed) 115 1 := scanned (by decide +kernel)

theorem balancedLine116 : Verified (closed ∘ signed) 116 1 := scanned (by decide +kernel)

theorem balancedLine117 : Verified (closed ∘ signed) 117 1 := scanned (by decide +kernel)

theorem balancedLine118 : Verified (closed ∘ signed) 118 1 := scanned (by decide +kernel)

theorem balancedLine119 : Verified (closed ∘ signed) 119 1 := scanned (by decide +kernel)

theorem balancedBlock112 : Verified (closed ∘ signed) 112 8 :=
  (@Verified.join (closed ∘ signed) 112 4 4
  (@Verified.join (closed ∘ signed) 112 2 2
  (@Verified.join (closed ∘ signed) 112 1 1
  balancedLine112
  balancedLine113)
  (@Verified.join (closed ∘ signed) 114 1 1
  balancedLine114
  balancedLine115))
  (@Verified.join (closed ∘ signed) 116 2 2
  (@Verified.join (closed ∘ signed) 116 1 1
  balancedLine116
  balancedLine117)
  (@Verified.join (closed ∘ signed) 118 1 1
  balancedLine118
  balancedLine119)))

-- XXZ.Atlas.Receipt120
theorem balancedLine120 : Verified (closed ∘ signed) 120 1 := scanned (by decide +kernel)

theorem balancedLine121 : Verified (closed ∘ signed) 121 1 := scanned (by decide +kernel)

theorem balancedLine122 : Verified (closed ∘ signed) 122 1 := scanned (by decide +kernel)

theorem balancedLine123 : Verified (closed ∘ signed) 123 1 := scanned (by decide +kernel)

theorem balancedLine124 : Verified (closed ∘ signed) 124 1 := scanned (by decide +kernel)

theorem balancedLine125 : Verified (closed ∘ signed) 125 1 := scanned (by decide +kernel)

theorem balancedLine126 : Verified (closed ∘ signed) 126 1 := scanned (by decide +kernel)

theorem balancedLine127 : Verified (closed ∘ signed) 127 1 := scanned (by decide +kernel)

theorem balancedBlock120 : Verified (closed ∘ signed) 120 8 :=
  (@Verified.join (closed ∘ signed) 120 4 4
  (@Verified.join (closed ∘ signed) 120 2 2
  (@Verified.join (closed ∘ signed) 120 1 1
  balancedLine120
  balancedLine121)
  (@Verified.join (closed ∘ signed) 122 1 1
  balancedLine122
  balancedLine123))
  (@Verified.join (closed ∘ signed) 124 2 2
  (@Verified.join (closed ∘ signed) 124 1 1
  balancedLine124
  balancedLine125)
  (@Verified.join (closed ∘ signed) 126 1 1
  balancedLine126
  balancedLine127)))

-- XXZ.Atlas.Receipt128
theorem balancedLine128 : Verified (closed ∘ signed) 128 1 := scanned (by decide +kernel)

theorem balancedLine129 : Verified (closed ∘ signed) 129 1 := scanned (by decide +kernel)

theorem balancedLine130 : Verified (closed ∘ signed) 130 1 := scanned (by decide +kernel)

theorem balancedLine131 : Verified (closed ∘ signed) 131 1 := scanned (by decide +kernel)

theorem balancedLine132 : Verified (closed ∘ signed) 132 1 := scanned (by decide +kernel)

theorem balancedLine133 : Verified (closed ∘ signed) 133 1 := scanned (by decide +kernel)

theorem balancedLine134 : Verified (closed ∘ signed) 134 1 := scanned (by decide +kernel)

theorem balancedLine135 : Verified (closed ∘ signed) 135 1 := scanned (by decide +kernel)

theorem balancedBlock128 : Verified (closed ∘ signed) 128 8 :=
  (@Verified.join (closed ∘ signed) 128 4 4
  (@Verified.join (closed ∘ signed) 128 2 2
  (@Verified.join (closed ∘ signed) 128 1 1
  balancedLine128
  balancedLine129)
  (@Verified.join (closed ∘ signed) 130 1 1
  balancedLine130
  balancedLine131))
  (@Verified.join (closed ∘ signed) 132 2 2
  (@Verified.join (closed ∘ signed) 132 1 1
  balancedLine132
  balancedLine133)
  (@Verified.join (closed ∘ signed) 134 1 1
  balancedLine134
  balancedLine135)))

-- XXZ.Atlas.Receipt136
theorem balancedLine136 : Verified (closed ∘ signed) 136 1 := scanned (by decide +kernel)

theorem balancedLine137 : Verified (closed ∘ signed) 137 1 := scanned (by decide +kernel)

theorem balancedLine138 : Verified (closed ∘ signed) 138 1 := scanned (by decide +kernel)

theorem balancedLine139 : Verified (closed ∘ signed) 139 1 := scanned (by decide +kernel)

theorem balancedLine140 : Verified (closed ∘ signed) 140 1 := scanned (by decide +kernel)

theorem balancedLine141 : Verified (closed ∘ signed) 141 1 := scanned (by decide +kernel)

theorem balancedLine142 : Verified (closed ∘ signed) 142 1 := scanned (by decide +kernel)

theorem balancedLine143 : Verified (closed ∘ signed) 143 1 := scanned (by decide +kernel)

theorem balancedBlock136 : Verified (closed ∘ signed) 136 8 :=
  (@Verified.join (closed ∘ signed) 136 4 4
  (@Verified.join (closed ∘ signed) 136 2 2
  (@Verified.join (closed ∘ signed) 136 1 1
  balancedLine136
  balancedLine137)
  (@Verified.join (closed ∘ signed) 138 1 1
  balancedLine138
  balancedLine139))
  (@Verified.join (closed ∘ signed) 140 2 2
  (@Verified.join (closed ∘ signed) 140 1 1
  balancedLine140
  balancedLine141)
  (@Verified.join (closed ∘ signed) 142 1 1
  balancedLine142
  balancedLine143)))

-- XXZ.Atlas.Receipt144
theorem balancedLine144 : Verified (closed ∘ signed) 144 1 := scanned (by decide +kernel)

theorem balancedLine145 : Verified (closed ∘ signed) 145 1 := scanned (by decide +kernel)

theorem balancedLine146 : Verified (closed ∘ signed) 146 1 := scanned (by decide +kernel)

theorem balancedLine147 : Verified (closed ∘ signed) 147 1 := scanned (by decide +kernel)

theorem balancedLine148 : Verified (closed ∘ signed) 148 1 := scanned (by decide +kernel)

theorem balancedLine149 : Verified (closed ∘ signed) 149 1 := scanned (by decide +kernel)

theorem balancedLine150 : Verified (closed ∘ signed) 150 1 := scanned (by decide +kernel)

theorem balancedLine151 : Verified (closed ∘ signed) 151 1 := scanned (by decide +kernel)

theorem balancedBlock144 : Verified (closed ∘ signed) 144 8 :=
  (@Verified.join (closed ∘ signed) 144 4 4
  (@Verified.join (closed ∘ signed) 144 2 2
  (@Verified.join (closed ∘ signed) 144 1 1
  balancedLine144
  balancedLine145)
  (@Verified.join (closed ∘ signed) 146 1 1
  balancedLine146
  balancedLine147))
  (@Verified.join (closed ∘ signed) 148 2 2
  (@Verified.join (closed ∘ signed) 148 1 1
  balancedLine148
  balancedLine149)
  (@Verified.join (closed ∘ signed) 150 1 1
  balancedLine150
  balancedLine151)))

-- XXZ.Atlas.Receipt152
theorem balancedLine152 : Verified (closed ∘ signed) 152 1 := scanned (by decide +kernel)

theorem balancedLine153 : Verified (closed ∘ signed) 153 1 := scanned (by decide +kernel)

theorem balancedLine154 : Verified (closed ∘ signed) 154 1 := scanned (by decide +kernel)

theorem balancedLine155 : Verified (closed ∘ signed) 155 1 := scanned (by decide +kernel)

theorem balancedLine156 : Verified (closed ∘ signed) 156 1 := scanned (by decide +kernel)

theorem balancedLine157 : Verified (closed ∘ signed) 157 1 := scanned (by decide +kernel)

theorem balancedLine158 : Verified (closed ∘ signed) 158 1 := scanned (by decide +kernel)

theorem balancedLine159 : Verified (closed ∘ signed) 159 1 := scanned (by decide +kernel)

theorem balancedBlock152 : Verified (closed ∘ signed) 152 8 :=
  (@Verified.join (closed ∘ signed) 152 4 4
  (@Verified.join (closed ∘ signed) 152 2 2
  (@Verified.join (closed ∘ signed) 152 1 1
  balancedLine152
  balancedLine153)
  (@Verified.join (closed ∘ signed) 154 1 1
  balancedLine154
  balancedLine155))
  (@Verified.join (closed ∘ signed) 156 2 2
  (@Verified.join (closed ∘ signed) 156 1 1
  balancedLine156
  balancedLine157)
  (@Verified.join (closed ∘ signed) 158 1 1
  balancedLine158
  balancedLine159)))

-- XXZ.Atlas.Receipt160
theorem balancedLine160 : Verified (closed ∘ signed) 160 1 := scanned (by decide +kernel)

theorem balancedLine161 : Verified (closed ∘ signed) 161 1 := scanned (by decide +kernel)

theorem balancedLine162 : Verified (closed ∘ signed) 162 1 := scanned (by decide +kernel)

theorem balancedLine163 : Verified (closed ∘ signed) 163 1 := scanned (by decide +kernel)

theorem balancedLine164 : Verified (closed ∘ signed) 164 1 := scanned (by decide +kernel)

theorem balancedLine165 : Verified (closed ∘ signed) 165 1 := scanned (by decide +kernel)

theorem balancedLine166 : Verified (closed ∘ signed) 166 1 := scanned (by decide +kernel)

theorem balancedLine167 : Verified (closed ∘ signed) 167 1 := scanned (by decide +kernel)

theorem balancedBlock160 : Verified (closed ∘ signed) 160 8 :=
  (@Verified.join (closed ∘ signed) 160 4 4
  (@Verified.join (closed ∘ signed) 160 2 2
  (@Verified.join (closed ∘ signed) 160 1 1
  balancedLine160
  balancedLine161)
  (@Verified.join (closed ∘ signed) 162 1 1
  balancedLine162
  balancedLine163))
  (@Verified.join (closed ∘ signed) 164 2 2
  (@Verified.join (closed ∘ signed) 164 1 1
  balancedLine164
  balancedLine165)
  (@Verified.join (closed ∘ signed) 166 1 1
  balancedLine166
  balancedLine167)))

-- XXZ.Atlas.Receipt168
theorem balancedLine168 : Verified (closed ∘ signed) 168 1 := scanned (by decide +kernel)

theorem balancedLine169 : Verified (closed ∘ signed) 169 1 := scanned (by decide +kernel)

theorem balancedLine170 : Verified (closed ∘ signed) 170 1 := scanned (by decide +kernel)

theorem balancedLine171 : Verified (closed ∘ signed) 171 1 := scanned (by decide +kernel)

theorem balancedLine172 : Verified (closed ∘ signed) 172 1 := scanned (by decide +kernel)

theorem balancedLine173 : Verified (closed ∘ signed) 173 1 := scanned (by decide +kernel)

theorem balancedLine174 : Verified (closed ∘ signed) 174 1 := scanned (by decide +kernel)

theorem balancedLine175 : Verified (closed ∘ signed) 175 1 := scanned (by decide +kernel)

theorem balancedBlock168 : Verified (closed ∘ signed) 168 8 :=
  (@Verified.join (closed ∘ signed) 168 4 4
  (@Verified.join (closed ∘ signed) 168 2 2
  (@Verified.join (closed ∘ signed) 168 1 1
  balancedLine168
  balancedLine169)
  (@Verified.join (closed ∘ signed) 170 1 1
  balancedLine170
  balancedLine171))
  (@Verified.join (closed ∘ signed) 172 2 2
  (@Verified.join (closed ∘ signed) 172 1 1
  balancedLine172
  balancedLine173)
  (@Verified.join (closed ∘ signed) 174 1 1
  balancedLine174
  balancedLine175)))

-- XXZ.Atlas.Receipt176
theorem balancedLine176 : Verified (closed ∘ signed) 176 1 := scanned (by decide +kernel)

theorem balancedLine177 : Verified (closed ∘ signed) 177 1 := scanned (by decide +kernel)

theorem balancedLine178 : Verified (closed ∘ signed) 178 1 := scanned (by decide +kernel)

theorem balancedLine179 : Verified (closed ∘ signed) 179 1 := scanned (by decide +kernel)

theorem balancedLine180 : Verified (closed ∘ signed) 180 1 := scanned (by decide +kernel)

theorem balancedLine181 : Verified (closed ∘ signed) 181 1 := scanned (by decide +kernel)

theorem balancedLine182 : Verified (closed ∘ signed) 182 1 := scanned (by decide +kernel)

theorem balancedLine183 : Verified (closed ∘ signed) 183 1 := scanned (by decide +kernel)

theorem balancedBlock176 : Verified (closed ∘ signed) 176 8 :=
  (@Verified.join (closed ∘ signed) 176 4 4
  (@Verified.join (closed ∘ signed) 176 2 2
  (@Verified.join (closed ∘ signed) 176 1 1
  balancedLine176
  balancedLine177)
  (@Verified.join (closed ∘ signed) 178 1 1
  balancedLine178
  balancedLine179))
  (@Verified.join (closed ∘ signed) 180 2 2
  (@Verified.join (closed ∘ signed) 180 1 1
  balancedLine180
  balancedLine181)
  (@Verified.join (closed ∘ signed) 182 1 1
  balancedLine182
  balancedLine183)))

-- XXZ.Atlas.Receipt184
theorem balancedLine184 : Verified (closed ∘ signed) 184 1 := scanned (by decide +kernel)

theorem balancedLine185 : Verified (closed ∘ signed) 185 1 := scanned (by decide +kernel)

theorem balancedLine186 : Verified (closed ∘ signed) 186 1 := scanned (by decide +kernel)

theorem balancedLine187 : Verified (closed ∘ signed) 187 1 := scanned (by decide +kernel)

theorem balancedLine188 : Verified (closed ∘ signed) 188 1 := scanned (by decide +kernel)

theorem balancedLine189 : Verified (closed ∘ signed) 189 1 := scanned (by decide +kernel)

theorem balancedLine190 : Verified (closed ∘ signed) 190 1 := scanned (by decide +kernel)

theorem balancedLine191 : Verified (closed ∘ signed) 191 1 := scanned (by decide +kernel)

theorem balancedBlock184 : Verified (closed ∘ signed) 184 8 :=
  (@Verified.join (closed ∘ signed) 184 4 4
  (@Verified.join (closed ∘ signed) 184 2 2
  (@Verified.join (closed ∘ signed) 184 1 1
  balancedLine184
  balancedLine185)
  (@Verified.join (closed ∘ signed) 186 1 1
  balancedLine186
  balancedLine187))
  (@Verified.join (closed ∘ signed) 188 2 2
  (@Verified.join (closed ∘ signed) 188 1 1
  balancedLine188
  balancedLine189)
  (@Verified.join (closed ∘ signed) 190 1 1
  balancedLine190
  balancedLine191)))

-- XXZ.Atlas.Receipt192
theorem balancedLine192 : Verified (closed ∘ signed) 192 1 := scanned (by decide +kernel)

theorem balancedLine193 : Verified (closed ∘ signed) 193 1 := scanned (by decide +kernel)

theorem balancedLine194 : Verified (closed ∘ signed) 194 1 := scanned (by decide +kernel)

theorem balancedLine195 : Verified (closed ∘ signed) 195 1 := scanned (by decide +kernel)

theorem balancedLine196 : Verified (closed ∘ signed) 196 1 := scanned (by decide +kernel)

theorem balancedLine197 : Verified (closed ∘ signed) 197 1 := scanned (by decide +kernel)

theorem balancedLine198 : Verified (closed ∘ signed) 198 1 := scanned (by decide +kernel)

theorem balancedLine199 : Verified (closed ∘ signed) 199 1 := scanned (by decide +kernel)

theorem balancedBlock192 : Verified (closed ∘ signed) 192 8 :=
  (@Verified.join (closed ∘ signed) 192 4 4
  (@Verified.join (closed ∘ signed) 192 2 2
  (@Verified.join (closed ∘ signed) 192 1 1
  balancedLine192
  balancedLine193)
  (@Verified.join (closed ∘ signed) 194 1 1
  balancedLine194
  balancedLine195))
  (@Verified.join (closed ∘ signed) 196 2 2
  (@Verified.join (closed ∘ signed) 196 1 1
  balancedLine196
  balancedLine197)
  (@Verified.join (closed ∘ signed) 198 1 1
  balancedLine198
  balancedLine199)))

-- XXZ.Atlas.Receipt200
theorem balancedLine200 : Verified (closed ∘ signed) 200 1 := scanned (by decide +kernel)

theorem balancedLine201 : Verified (closed ∘ signed) 201 1 := scanned (by decide +kernel)

theorem balancedLine202 : Verified (closed ∘ signed) 202 1 := scanned (by decide +kernel)

theorem balancedLine203 : Verified (closed ∘ signed) 203 1 := scanned (by decide +kernel)

theorem balancedLine204 : Verified (closed ∘ signed) 204 1 := scanned (by decide +kernel)

theorem balancedLine205 : Verified (closed ∘ signed) 205 1 := scanned (by decide +kernel)

theorem balancedLine206 : Verified (closed ∘ signed) 206 1 := scanned (by decide +kernel)

theorem balancedLine207 : Verified (closed ∘ signed) 207 1 := scanned (by decide +kernel)

theorem balancedBlock200 : Verified (closed ∘ signed) 200 8 :=
  (@Verified.join (closed ∘ signed) 200 4 4
  (@Verified.join (closed ∘ signed) 200 2 2
  (@Verified.join (closed ∘ signed) 200 1 1
  balancedLine200
  balancedLine201)
  (@Verified.join (closed ∘ signed) 202 1 1
  balancedLine202
  balancedLine203))
  (@Verified.join (closed ∘ signed) 204 2 2
  (@Verified.join (closed ∘ signed) 204 1 1
  balancedLine204
  balancedLine205)
  (@Verified.join (closed ∘ signed) 206 1 1
  balancedLine206
  balancedLine207)))

-- XXZ.Atlas.Receipt208
theorem balancedLine208 : Verified (closed ∘ signed) 208 1 := scanned (by decide +kernel)

theorem balancedLine209 : Verified (closed ∘ signed) 209 1 := scanned (by decide +kernel)

theorem balancedLine210 : Verified (closed ∘ signed) 210 1 := scanned (by decide +kernel)

theorem balancedLine211 : Verified (closed ∘ signed) 211 1 := scanned (by decide +kernel)

theorem balancedLine212 : Verified (closed ∘ signed) 212 1 := scanned (by decide +kernel)

theorem balancedLine213 : Verified (closed ∘ signed) 213 1 := scanned (by decide +kernel)

theorem balancedLine214 : Verified (closed ∘ signed) 214 1 := scanned (by decide +kernel)

theorem balancedLine215 : Verified (closed ∘ signed) 215 1 := scanned (by decide +kernel)

theorem balancedBlock208 : Verified (closed ∘ signed) 208 8 :=
  (@Verified.join (closed ∘ signed) 208 4 4
  (@Verified.join (closed ∘ signed) 208 2 2
  (@Verified.join (closed ∘ signed) 208 1 1
  balancedLine208
  balancedLine209)
  (@Verified.join (closed ∘ signed) 210 1 1
  balancedLine210
  balancedLine211))
  (@Verified.join (closed ∘ signed) 212 2 2
  (@Verified.join (closed ∘ signed) 212 1 1
  balancedLine212
  balancedLine213)
  (@Verified.join (closed ∘ signed) 214 1 1
  balancedLine214
  balancedLine215)))

-- XXZ.Atlas.Receipt216
theorem balancedLine216 : Verified (closed ∘ signed) 216 1 := scanned (by decide +kernel)

theorem balancedLine217 : Verified (closed ∘ signed) 217 1 := scanned (by decide +kernel)

theorem balancedLine218 : Verified (closed ∘ signed) 218 1 := scanned (by decide +kernel)

theorem balancedLine219 : Verified (closed ∘ signed) 219 1 := scanned (by decide +kernel)

theorem balancedLine220 : Verified (closed ∘ signed) 220 1 := scanned (by decide +kernel)

theorem balancedLine221 : Verified (closed ∘ signed) 221 1 := scanned (by decide +kernel)

theorem balancedLine222 : Verified (closed ∘ signed) 222 1 := scanned (by decide +kernel)

theorem balancedLine223 : Verified (closed ∘ signed) 223 1 := scanned (by decide +kernel)

theorem balancedBlock216 : Verified (closed ∘ signed) 216 8 :=
  (@Verified.join (closed ∘ signed) 216 4 4
  (@Verified.join (closed ∘ signed) 216 2 2
  (@Verified.join (closed ∘ signed) 216 1 1
  balancedLine216
  balancedLine217)
  (@Verified.join (closed ∘ signed) 218 1 1
  balancedLine218
  balancedLine219))
  (@Verified.join (closed ∘ signed) 220 2 2
  (@Verified.join (closed ∘ signed) 220 1 1
  balancedLine220
  balancedLine221)
  (@Verified.join (closed ∘ signed) 222 1 1
  balancedLine222
  balancedLine223)))

-- XXZ.Atlas.Receipt224
theorem balancedLine224 : Verified (closed ∘ signed) 224 1 := scanned (by decide +kernel)

theorem balancedLine225 : Verified (closed ∘ signed) 225 1 := scanned (by decide +kernel)

theorem balancedLine226 : Verified (closed ∘ signed) 226 1 := scanned (by decide +kernel)

theorem balancedLine227 : Verified (closed ∘ signed) 227 1 := scanned (by decide +kernel)

theorem balancedLine228 : Verified (closed ∘ signed) 228 1 := scanned (by decide +kernel)

theorem balancedLine229 : Verified (closed ∘ signed) 229 1 := scanned (by decide +kernel)

theorem balancedLine230 : Verified (closed ∘ signed) 230 1 := scanned (by decide +kernel)

theorem balancedLine231 : Verified (closed ∘ signed) 231 1 := scanned (by decide +kernel)

theorem balancedBlock224 : Verified (closed ∘ signed) 224 8 :=
  (@Verified.join (closed ∘ signed) 224 4 4
  (@Verified.join (closed ∘ signed) 224 2 2
  (@Verified.join (closed ∘ signed) 224 1 1
  balancedLine224
  balancedLine225)
  (@Verified.join (closed ∘ signed) 226 1 1
  balancedLine226
  balancedLine227))
  (@Verified.join (closed ∘ signed) 228 2 2
  (@Verified.join (closed ∘ signed) 228 1 1
  balancedLine228
  balancedLine229)
  (@Verified.join (closed ∘ signed) 230 1 1
  balancedLine230
  balancedLine231)))

-- XXZ.Atlas.Receipt232
theorem balancedLine232 : Verified (closed ∘ signed) 232 1 := scanned (by decide +kernel)

theorem balancedLine233 : Verified (closed ∘ signed) 233 1 := scanned (by decide +kernel)

theorem balancedLine234 : Verified (closed ∘ signed) 234 1 := scanned (by decide +kernel)

theorem balancedLine235 : Verified (closed ∘ signed) 235 1 := scanned (by decide +kernel)

theorem balancedLine236 : Verified (closed ∘ signed) 236 1 := scanned (by decide +kernel)

theorem balancedLine237 : Verified (closed ∘ signed) 237 1 := scanned (by decide +kernel)

theorem balancedLine238 : Verified (closed ∘ signed) 238 1 := scanned (by decide +kernel)

theorem balancedLine239 : Verified (closed ∘ signed) 239 1 := scanned (by decide +kernel)

theorem balancedBlock232 : Verified (closed ∘ signed) 232 8 :=
  (@Verified.join (closed ∘ signed) 232 4 4
  (@Verified.join (closed ∘ signed) 232 2 2
  (@Verified.join (closed ∘ signed) 232 1 1
  balancedLine232
  balancedLine233)
  (@Verified.join (closed ∘ signed) 234 1 1
  balancedLine234
  balancedLine235))
  (@Verified.join (closed ∘ signed) 236 2 2
  (@Verified.join (closed ∘ signed) 236 1 1
  balancedLine236
  balancedLine237)
  (@Verified.join (closed ∘ signed) 238 1 1
  balancedLine238
  balancedLine239)))

-- XXZ.Atlas.Receipt240
theorem balancedLine240 : Verified (closed ∘ signed) 240 1 := scanned (by decide +kernel)

theorem balancedLine241 : Verified (closed ∘ signed) 241 1 := scanned (by decide +kernel)

theorem balancedLine242 : Verified (closed ∘ signed) 242 1 := scanned (by decide +kernel)

theorem balancedLine243 : Verified (closed ∘ signed) 243 1 := scanned (by decide +kernel)

theorem balancedLine244 : Verified (closed ∘ signed) 244 1 := scanned (by decide +kernel)

theorem balancedLine245 : Verified (closed ∘ signed) 245 1 := scanned (by decide +kernel)

theorem balancedLine246 : Verified (closed ∘ signed) 246 1 := scanned (by decide +kernel)

theorem balancedLine247 : Verified (closed ∘ signed) 247 1 := scanned (by decide +kernel)

theorem balancedBlock240 : Verified (closed ∘ signed) 240 8 :=
  (@Verified.join (closed ∘ signed) 240 4 4
  (@Verified.join (closed ∘ signed) 240 2 2
  (@Verified.join (closed ∘ signed) 240 1 1
  balancedLine240
  balancedLine241)
  (@Verified.join (closed ∘ signed) 242 1 1
  balancedLine242
  balancedLine243))
  (@Verified.join (closed ∘ signed) 244 2 2
  (@Verified.join (closed ∘ signed) 244 1 1
  balancedLine244
  balancedLine245)
  (@Verified.join (closed ∘ signed) 246 1 1
  balancedLine246
  balancedLine247)))

-- XXZ.Atlas.Receipt248
theorem balancedLine248 : Verified (closed ∘ signed) 248 1 := scanned (by decide +kernel)

theorem balancedLine249 : Verified (closed ∘ signed) 249 1 := scanned (by decide +kernel)

theorem balancedLine250 : Verified (closed ∘ signed) 250 1 := scanned (by decide +kernel)

theorem balancedLine251 : Verified (closed ∘ signed) 251 1 := scanned (by decide +kernel)

theorem balancedLine252 : Verified (closed ∘ signed) 252 1 := scanned (by decide +kernel)

theorem balancedLine253 : Verified (closed ∘ signed) 253 1 := scanned (by decide +kernel)

theorem balancedLine254 : Verified (closed ∘ signed) 254 1 := scanned (by decide +kernel)

theorem balancedLine255 : Verified (closed ∘ signed) 255 1 := scanned (by decide +kernel)

theorem balancedBlock248 : Verified (closed ∘ signed) 248 8 :=
  (@Verified.join (closed ∘ signed) 248 4 4
  (@Verified.join (closed ∘ signed) 248 2 2
  (@Verified.join (closed ∘ signed) 248 1 1
  balancedLine248
  balancedLine249)
  (@Verified.join (closed ∘ signed) 250 1 1
  balancedLine250
  balancedLine251))
  (@Verified.join (closed ∘ signed) 252 2 2
  (@Verified.join (closed ∘ signed) 252 1 1
  balancedLine252
  balancedLine253)
  (@Verified.join (closed ∘ signed) 254 1 1
  balancedLine254
  balancedLine255)))

-- XXZ.Atlas.Receipt256
theorem balancedLine256 : Verified (closed ∘ signed) 256 1 := scanned (by decide +kernel)

theorem balancedLine257 : Verified (closed ∘ signed) 257 1 := scanned (by decide +kernel)

theorem balancedLine258 : Verified (closed ∘ signed) 258 1 := scanned (by decide +kernel)

theorem balancedLine259 : Verified (closed ∘ signed) 259 1 := scanned (by decide +kernel)

theorem balancedLine260 : Verified (closed ∘ signed) 260 1 := scanned (by decide +kernel)

theorem balancedLine261 : Verified (closed ∘ signed) 261 1 := scanned (by decide +kernel)

theorem balancedLine262 : Verified (closed ∘ signed) 262 1 := scanned (by decide +kernel)

theorem balancedLine263 : Verified (closed ∘ signed) 263 1 := scanned (by decide +kernel)

theorem balancedBlock256 : Verified (closed ∘ signed) 256 8 :=
  (@Verified.join (closed ∘ signed) 256 4 4
  (@Verified.join (closed ∘ signed) 256 2 2
  (@Verified.join (closed ∘ signed) 256 1 1
  balancedLine256
  balancedLine257)
  (@Verified.join (closed ∘ signed) 258 1 1
  balancedLine258
  balancedLine259))
  (@Verified.join (closed ∘ signed) 260 2 2
  (@Verified.join (closed ∘ signed) 260 1 1
  balancedLine260
  balancedLine261)
  (@Verified.join (closed ∘ signed) 262 1 1
  balancedLine262
  balancedLine263)))

-- XXZ.Atlas.Receipt264
theorem balancedLine264 : Verified (closed ∘ signed) 264 1 := scanned (by decide +kernel)

theorem balancedLine265 : Verified (closed ∘ signed) 265 1 := scanned (by decide +kernel)

theorem balancedLine266 : Verified (closed ∘ signed) 266 1 := scanned (by decide +kernel)

theorem balancedLine267 : Verified (closed ∘ signed) 267 1 := scanned (by decide +kernel)

theorem balancedLine268 : Verified (closed ∘ signed) 268 1 := scanned (by decide +kernel)

theorem balancedLine269 : Verified (closed ∘ signed) 269 1 := scanned (by decide +kernel)

theorem balancedLine270 : Verified (closed ∘ signed) 270 1 := scanned (by decide +kernel)

theorem balancedLine271 : Verified (closed ∘ signed) 271 1 := scanned (by decide +kernel)

theorem balancedBlock264 : Verified (closed ∘ signed) 264 8 :=
  (@Verified.join (closed ∘ signed) 264 4 4
  (@Verified.join (closed ∘ signed) 264 2 2
  (@Verified.join (closed ∘ signed) 264 1 1
  balancedLine264
  balancedLine265)
  (@Verified.join (closed ∘ signed) 266 1 1
  balancedLine266
  balancedLine267))
  (@Verified.join (closed ∘ signed) 268 2 2
  (@Verified.join (closed ∘ signed) 268 1 1
  balancedLine268
  balancedLine269)
  (@Verified.join (closed ∘ signed) 270 1 1
  balancedLine270
  balancedLine271)))

-- XXZ.Atlas.Receipt272
theorem balancedLine272 : Verified (closed ∘ signed) 272 1 := scanned (by decide +kernel)

theorem balancedLine273 : Verified (closed ∘ signed) 273 1 := scanned (by decide +kernel)

theorem balancedLine274 : Verified (closed ∘ signed) 274 1 := scanned (by decide +kernel)

theorem balancedLine275 : Verified (closed ∘ signed) 275 1 := scanned (by decide +kernel)

theorem balancedLine276 : Verified (closed ∘ signed) 276 1 := scanned (by decide +kernel)

theorem balancedLine277 : Verified (closed ∘ signed) 277 1 := scanned (by decide +kernel)

theorem balancedLine278 : Verified (closed ∘ signed) 278 1 := scanned (by decide +kernel)

theorem balancedLine279 : Verified (closed ∘ signed) 279 1 := scanned (by decide +kernel)

theorem balancedBlock272 : Verified (closed ∘ signed) 272 8 :=
  (@Verified.join (closed ∘ signed) 272 4 4
  (@Verified.join (closed ∘ signed) 272 2 2
  (@Verified.join (closed ∘ signed) 272 1 1
  balancedLine272
  balancedLine273)
  (@Verified.join (closed ∘ signed) 274 1 1
  balancedLine274
  balancedLine275))
  (@Verified.join (closed ∘ signed) 276 2 2
  (@Verified.join (closed ∘ signed) 276 1 1
  balancedLine276
  balancedLine277)
  (@Verified.join (closed ∘ signed) 278 1 1
  balancedLine278
  balancedLine279)))

-- XXZ.Atlas.Receipt280
theorem balancedLine280 : Verified (closed ∘ signed) 280 1 := scanned (by decide +kernel)

theorem balancedLine281 : Verified (closed ∘ signed) 281 1 := scanned (by decide +kernel)

theorem balancedLine282 : Verified (closed ∘ signed) 282 1 := scanned (by decide +kernel)

theorem balancedLine283 : Verified (closed ∘ signed) 283 1 := scanned (by decide +kernel)

theorem balancedLine284 : Verified (closed ∘ signed) 284 1 := scanned (by decide +kernel)

theorem balancedLine285 : Verified (closed ∘ signed) 285 1 := scanned (by decide +kernel)

theorem balancedLine286 : Verified (closed ∘ signed) 286 1 := scanned (by decide +kernel)

theorem balancedLine287 : Verified (closed ∘ signed) 287 1 := scanned (by decide +kernel)

theorem balancedBlock280 : Verified (closed ∘ signed) 280 8 :=
  (@Verified.join (closed ∘ signed) 280 4 4
  (@Verified.join (closed ∘ signed) 280 2 2
  (@Verified.join (closed ∘ signed) 280 1 1
  balancedLine280
  balancedLine281)
  (@Verified.join (closed ∘ signed) 282 1 1
  balancedLine282
  balancedLine283))
  (@Verified.join (closed ∘ signed) 284 2 2
  (@Verified.join (closed ∘ signed) 284 1 1
  balancedLine284
  balancedLine285)
  (@Verified.join (closed ∘ signed) 286 1 1
  balancedLine286
  balancedLine287)))

-- XXZ.Atlas.Receipt288
theorem balancedLine288 : Verified (closed ∘ signed) 288 1 := scanned (by decide +kernel)

theorem balancedLine289 : Verified (closed ∘ signed) 289 1 := scanned (by decide +kernel)

theorem balancedLine290 : Verified (closed ∘ signed) 290 1 := scanned (by decide +kernel)

theorem balancedLine291 : Verified (closed ∘ signed) 291 1 := scanned (by decide +kernel)

theorem balancedLine292 : Verified (closed ∘ signed) 292 1 := scanned (by decide +kernel)

theorem balancedLine293 : Verified (closed ∘ signed) 293 1 := scanned (by decide +kernel)

theorem balancedLine294 : Verified (closed ∘ signed) 294 1 := scanned (by decide +kernel)

theorem balancedLine295 : Verified (closed ∘ signed) 295 1 := scanned (by decide +kernel)

theorem balancedBlock288 : Verified (closed ∘ signed) 288 8 :=
  (@Verified.join (closed ∘ signed) 288 4 4
  (@Verified.join (closed ∘ signed) 288 2 2
  (@Verified.join (closed ∘ signed) 288 1 1
  balancedLine288
  balancedLine289)
  (@Verified.join (closed ∘ signed) 290 1 1
  balancedLine290
  balancedLine291))
  (@Verified.join (closed ∘ signed) 292 2 2
  (@Verified.join (closed ∘ signed) 292 1 1
  balancedLine292
  balancedLine293)
  (@Verified.join (closed ∘ signed) 294 1 1
  balancedLine294
  balancedLine295)))

-- XXZ.Atlas.Receipt296
theorem balancedLine296 : Verified (closed ∘ signed) 296 1 := scanned (by decide +kernel)

theorem balancedLine297 : Verified (closed ∘ signed) 297 1 := scanned (by decide +kernel)

theorem balancedLine298 : Verified (closed ∘ signed) 298 1 := scanned (by decide +kernel)

theorem balancedLine299 : Verified (closed ∘ signed) 299 1 := scanned (by decide +kernel)

theorem balancedLine300 : Verified (closed ∘ signed) 300 1 := scanned (by decide +kernel)

theorem balancedLine301 : Verified (closed ∘ signed) 301 1 := scanned (by decide +kernel)

theorem balancedLine302 : Verified (closed ∘ signed) 302 1 := scanned (by decide +kernel)

theorem balancedLine303 : Verified (closed ∘ signed) 303 1 := scanned (by decide +kernel)

theorem balancedBlock296 : Verified (closed ∘ signed) 296 8 :=
  (@Verified.join (closed ∘ signed) 296 4 4
  (@Verified.join (closed ∘ signed) 296 2 2
  (@Verified.join (closed ∘ signed) 296 1 1
  balancedLine296
  balancedLine297)
  (@Verified.join (closed ∘ signed) 298 1 1
  balancedLine298
  balancedLine299))
  (@Verified.join (closed ∘ signed) 300 2 2
  (@Verified.join (closed ∘ signed) 300 1 1
  balancedLine300
  balancedLine301)
  (@Verified.join (closed ∘ signed) 302 1 1
  balancedLine302
  balancedLine303)))

-- XXZ.Atlas.Receipt304
theorem balancedLine304 : Verified (closed ∘ signed) 304 1 := scanned (by decide +kernel)

theorem balancedLine305 : Verified (closed ∘ signed) 305 1 := scanned (by decide +kernel)

theorem balancedLine306 : Verified (closed ∘ signed) 306 1 := scanned (by decide +kernel)

theorem balancedLine307 : Verified (closed ∘ signed) 307 1 := scanned (by decide +kernel)

theorem balancedLine308 : Verified (closed ∘ signed) 308 1 := scanned (by decide +kernel)

theorem balancedLine309 : Verified (closed ∘ signed) 309 1 := scanned (by decide +kernel)

theorem balancedLine310 : Verified (closed ∘ signed) 310 1 := scanned (by decide +kernel)

theorem balancedLine311 : Verified (closed ∘ signed) 311 1 := scanned (by decide +kernel)

theorem balancedBlock304 : Verified (closed ∘ signed) 304 8 :=
  (@Verified.join (closed ∘ signed) 304 4 4
  (@Verified.join (closed ∘ signed) 304 2 2
  (@Verified.join (closed ∘ signed) 304 1 1
  balancedLine304
  balancedLine305)
  (@Verified.join (closed ∘ signed) 306 1 1
  balancedLine306
  balancedLine307))
  (@Verified.join (closed ∘ signed) 308 2 2
  (@Verified.join (closed ∘ signed) 308 1 1
  balancedLine308
  balancedLine309)
  (@Verified.join (closed ∘ signed) 310 1 1
  balancedLine310
  balancedLine311)))

-- XXZ.Atlas.Receipt312
theorem balancedLine312 : Verified (closed ∘ signed) 312 1 := scanned (by decide +kernel)

theorem balancedBlock312 : Verified (closed ∘ signed) 312 1 :=
  balancedLine312

end XY.Square.Dots.Atlas.Singlet
