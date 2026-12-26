module

public import Hubbard.Trial.PanelsCosts

@[expose] public section
noncomputable section

namespace XY.Square.Dots.Atlas.Singlet

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

-- XXZ.Atlas.Debt0
theorem all_costsLine0 : Verified (rates codes remainder fees) 0 4 := scanned (by decide +kernel)

theorem all_costsLine4 : Verified (rates codes remainder fees) 4 4 := scanned (by decide +kernel)

theorem all_costsLine8 : Verified (rates codes remainder fees) 8 4 := scanned (by decide +kernel)

theorem all_costsLine12 : Verified (rates codes remainder fees) 12 4 := scanned (by decide +kernel)

theorem all_costsLine16 : Verified (rates codes remainder fees) 16 4 := scanned (by decide +kernel)

theorem all_costsLine20 : Verified (rates codes remainder fees) 20 4 := scanned (by decide +kernel)

theorem all_costsBlock0 : Verified (rates codes remainder fees) 0 24 :=
  (@Verified.join (rates codes remainder fees) 0 12 12
  (@Verified.join (rates codes remainder fees) 0 4 8
  all_costsLine0
  (@Verified.join (rates codes remainder fees) 4 4 4
  all_costsLine4
  all_costsLine8))
  (@Verified.join (rates codes remainder fees) 12 4 8
  all_costsLine12
  (@Verified.join (rates codes remainder fees) 16 4 4
  all_costsLine16
  all_costsLine20)))

-- XXZ.Atlas.Debt24
theorem all_costsLine24 : Verified (rates codes remainder fees) 24 4 := scanned (by decide +kernel)

theorem all_costsLine28 : Verified (rates codes remainder fees) 28 4 := scanned (by decide +kernel)

theorem all_costsLine32 : Verified (rates codes remainder fees) 32 4 := scanned (by decide +kernel)

theorem all_costsLine36 : Verified (rates codes remainder fees) 36 4 := scanned (by decide +kernel)

theorem all_costsLine40 : Verified (rates codes remainder fees) 40 4 := scanned (by decide +kernel)

theorem all_costsLine44 : Verified (rates codes remainder fees) 44 4 := scanned (by decide +kernel)

theorem all_costsBlock24 : Verified (rates codes remainder fees) 24 24 :=
  (@Verified.join (rates codes remainder fees) 24 12 12
  (@Verified.join (rates codes remainder fees) 24 4 8
  all_costsLine24
  (@Verified.join (rates codes remainder fees) 28 4 4
  all_costsLine28
  all_costsLine32))
  (@Verified.join (rates codes remainder fees) 36 4 8
  all_costsLine36
  (@Verified.join (rates codes remainder fees) 40 4 4
  all_costsLine40
  all_costsLine44)))

-- XXZ.Atlas.Debt48
theorem all_costsLine48 : Verified (rates codes remainder fees) 48 4 := scanned (by decide +kernel)

theorem all_costsLine52 : Verified (rates codes remainder fees) 52 4 := scanned (by decide +kernel)

theorem all_costsLine56 : Verified (rates codes remainder fees) 56 4 := scanned (by decide +kernel)

theorem all_costsLine60 : Verified (rates codes remainder fees) 60 4 := scanned (by decide +kernel)

theorem all_costsLine64 : Verified (rates codes remainder fees) 64 4 := scanned (by decide +kernel)

theorem all_costsLine68 : Verified (rates codes remainder fees) 68 4 := scanned (by decide +kernel)

theorem all_costsBlock48 : Verified (rates codes remainder fees) 48 24 :=
  (@Verified.join (rates codes remainder fees) 48 12 12
  (@Verified.join (rates codes remainder fees) 48 4 8
  all_costsLine48
  (@Verified.join (rates codes remainder fees) 52 4 4
  all_costsLine52
  all_costsLine56))
  (@Verified.join (rates codes remainder fees) 60 4 8
  all_costsLine60
  (@Verified.join (rates codes remainder fees) 64 4 4
  all_costsLine64
  all_costsLine68)))

-- XXZ.Atlas.Debt72
theorem all_costsLine72 : Verified (rates codes remainder fees) 72 4 := scanned (by decide +kernel)

theorem all_costsLine76 : Verified (rates codes remainder fees) 76 4 := scanned (by decide +kernel)

theorem all_costsLine80 : Verified (rates codes remainder fees) 80 4 := scanned (by decide +kernel)

theorem all_costsLine84 : Verified (rates codes remainder fees) 84 4 := scanned (by decide +kernel)

theorem all_costsLine88 : Verified (rates codes remainder fees) 88 4 := scanned (by decide +kernel)

theorem all_costsLine92 : Verified (rates codes remainder fees) 92 4 := scanned (by decide +kernel)

theorem all_costsBlock72 : Verified (rates codes remainder fees) 72 24 :=
  (@Verified.join (rates codes remainder fees) 72 12 12
  (@Verified.join (rates codes remainder fees) 72 4 8
  all_costsLine72
  (@Verified.join (rates codes remainder fees) 76 4 4
  all_costsLine76
  all_costsLine80))
  (@Verified.join (rates codes remainder fees) 84 4 8
  all_costsLine84
  (@Verified.join (rates codes remainder fees) 88 4 4
  all_costsLine88
  all_costsLine92)))

-- XXZ.Atlas.Debt96
theorem all_costsLine96 : Verified (rates codes remainder fees) 96 4 := scanned (by decide +kernel)

theorem all_costsLine100 : Verified (rates codes remainder fees) 100 4 := scanned (by decide +kernel)

theorem all_costsLine104 : Verified (rates codes remainder fees) 104 4 := scanned (by decide +kernel)

theorem all_costsLine108 : Verified (rates codes remainder fees) 108 4 := scanned (by decide +kernel)

theorem all_costsLine112 : Verified (rates codes remainder fees) 112 4 := scanned (by decide +kernel)

theorem all_costsLine116 : Verified (rates codes remainder fees) 116 4 := scanned (by decide +kernel)

theorem all_costsBlock96 : Verified (rates codes remainder fees) 96 24 :=
  (@Verified.join (rates codes remainder fees) 96 12 12
  (@Verified.join (rates codes remainder fees) 96 4 8
  all_costsLine96
  (@Verified.join (rates codes remainder fees) 100 4 4
  all_costsLine100
  all_costsLine104))
  (@Verified.join (rates codes remainder fees) 108 4 8
  all_costsLine108
  (@Verified.join (rates codes remainder fees) 112 4 4
  all_costsLine112
  all_costsLine116)))

-- XXZ.Atlas.Debt120
theorem all_costsLine120 : Verified (rates codes remainder fees) 120 4 := scanned (by decide +kernel)

theorem all_costsLine124 : Verified (rates codes remainder fees) 124 4 := scanned (by decide +kernel)

theorem all_costsLine128 : Verified (rates codes remainder fees) 128 4 := scanned (by decide +kernel)

theorem all_costsLine132 : Verified (rates codes remainder fees) 132 4 := scanned (by decide +kernel)

theorem all_costsLine136 : Verified (rates codes remainder fees) 136 4 := scanned (by decide +kernel)

theorem all_costsLine140 : Verified (rates codes remainder fees) 140 4 := scanned (by decide +kernel)

theorem all_costsBlock120 : Verified (rates codes remainder fees) 120 24 :=
  (@Verified.join (rates codes remainder fees) 120 12 12
  (@Verified.join (rates codes remainder fees) 120 4 8
  all_costsLine120
  (@Verified.join (rates codes remainder fees) 124 4 4
  all_costsLine124
  all_costsLine128))
  (@Verified.join (rates codes remainder fees) 132 4 8
  all_costsLine132
  (@Verified.join (rates codes remainder fees) 136 4 4
  all_costsLine136
  all_costsLine140)))

-- XXZ.Atlas.Debt144
theorem all_costsLine144 : Verified (rates codes remainder fees) 144 4 := scanned (by decide +kernel)

theorem all_costsLine148 : Verified (rates codes remainder fees) 148 4 := scanned (by decide +kernel)

theorem all_costsLine152 : Verified (rates codes remainder fees) 152 4 := scanned (by decide +kernel)

theorem all_costsLine156 : Verified (rates codes remainder fees) 156 4 := scanned (by decide +kernel)

theorem all_costsLine160 : Verified (rates codes remainder fees) 160 4 := scanned (by decide +kernel)

theorem all_costsLine164 : Verified (rates codes remainder fees) 164 4 := scanned (by decide +kernel)

theorem all_costsBlock144 : Verified (rates codes remainder fees) 144 24 :=
  (@Verified.join (rates codes remainder fees) 144 12 12
  (@Verified.join (rates codes remainder fees) 144 4 8
  all_costsLine144
  (@Verified.join (rates codes remainder fees) 148 4 4
  all_costsLine148
  all_costsLine152))
  (@Verified.join (rates codes remainder fees) 156 4 8
  all_costsLine156
  (@Verified.join (rates codes remainder fees) 160 4 4
  all_costsLine160
  all_costsLine164)))

-- XXZ.Atlas.Debt168
theorem all_costsLine168 : Verified (rates codes remainder fees) 168 4 := scanned (by decide +kernel)

theorem all_costsLine172 : Verified (rates codes remainder fees) 172 4 := scanned (by decide +kernel)

theorem all_costsLine176 : Verified (rates codes remainder fees) 176 4 := scanned (by decide +kernel)

theorem all_costsLine180 : Verified (rates codes remainder fees) 180 4 := scanned (by decide +kernel)

theorem all_costsLine184 : Verified (rates codes remainder fees) 184 4 := scanned (by decide +kernel)

theorem all_costsLine188 : Verified (rates codes remainder fees) 188 4 := scanned (by decide +kernel)

theorem all_costsBlock168 : Verified (rates codes remainder fees) 168 24 :=
  (@Verified.join (rates codes remainder fees) 168 12 12
  (@Verified.join (rates codes remainder fees) 168 4 8
  all_costsLine168
  (@Verified.join (rates codes remainder fees) 172 4 4
  all_costsLine172
  all_costsLine176))
  (@Verified.join (rates codes remainder fees) 180 4 8
  all_costsLine180
  (@Verified.join (rates codes remainder fees) 184 4 4
  all_costsLine184
  all_costsLine188)))

-- XXZ.Atlas.Debt192
theorem all_costsLine192 : Verified (rates codes remainder fees) 192 4 := scanned (by decide +kernel)

theorem all_costsLine196 : Verified (rates codes remainder fees) 196 4 := scanned (by decide +kernel)

theorem all_costsLine200 : Verified (rates codes remainder fees) 200 4 := scanned (by decide +kernel)

theorem all_costsLine204 : Verified (rates codes remainder fees) 204 4 := scanned (by decide +kernel)

theorem all_costsLine208 : Verified (rates codes remainder fees) 208 4 := scanned (by decide +kernel)

theorem all_costsLine212 : Verified (rates codes remainder fees) 212 4 := scanned (by decide +kernel)

theorem all_costsBlock192 : Verified (rates codes remainder fees) 192 24 :=
  (@Verified.join (rates codes remainder fees) 192 12 12
  (@Verified.join (rates codes remainder fees) 192 4 8
  all_costsLine192
  (@Verified.join (rates codes remainder fees) 196 4 4
  all_costsLine196
  all_costsLine200))
  (@Verified.join (rates codes remainder fees) 204 4 8
  all_costsLine204
  (@Verified.join (rates codes remainder fees) 208 4 4
  all_costsLine208
  all_costsLine212)))

-- XXZ.Atlas.Debt216
theorem all_costsLine216 : Verified (rates codes remainder fees) 216 4 := scanned (by decide +kernel)

theorem all_costsLine220 : Verified (rates codes remainder fees) 220 4 := scanned (by decide +kernel)

theorem all_costsLine224 : Verified (rates codes remainder fees) 224 4 := scanned (by decide +kernel)

theorem all_costsLine228 : Verified (rates codes remainder fees) 228 4 := scanned (by decide +kernel)

theorem all_costsLine232 : Verified (rates codes remainder fees) 232 4 := scanned (by decide +kernel)

theorem all_costsLine236 : Verified (rates codes remainder fees) 236 4 := scanned (by decide +kernel)

theorem all_costsBlock216 : Verified (rates codes remainder fees) 216 24 :=
  (@Verified.join (rates codes remainder fees) 216 12 12
  (@Verified.join (rates codes remainder fees) 216 4 8
  all_costsLine216
  (@Verified.join (rates codes remainder fees) 220 4 4
  all_costsLine220
  all_costsLine224))
  (@Verified.join (rates codes remainder fees) 228 4 8
  all_costsLine228
  (@Verified.join (rates codes remainder fees) 232 4 4
  all_costsLine232
  all_costsLine236)))

-- XXZ.Atlas.Debt240
theorem all_costsLine240 : Verified (rates codes remainder fees) 240 4 := scanned (by decide +kernel)

theorem all_costsLine244 : Verified (rates codes remainder fees) 244 4 := scanned (by decide +kernel)

theorem all_costsLine248 : Verified (rates codes remainder fees) 248 4 := scanned (by decide +kernel)

theorem all_costsLine252 : Verified (rates codes remainder fees) 252 4 := scanned (by decide +kernel)

theorem all_costsLine256 : Verified (rates codes remainder fees) 256 4 := scanned (by decide +kernel)

theorem all_costsLine260 : Verified (rates codes remainder fees) 260 4 := scanned (by decide +kernel)

theorem all_costsBlock240 : Verified (rates codes remainder fees) 240 24 :=
  (@Verified.join (rates codes remainder fees) 240 12 12
  (@Verified.join (rates codes remainder fees) 240 4 8
  all_costsLine240
  (@Verified.join (rates codes remainder fees) 244 4 4
  all_costsLine244
  all_costsLine248))
  (@Verified.join (rates codes remainder fees) 252 4 8
  all_costsLine252
  (@Verified.join (rates codes remainder fees) 256 4 4
  all_costsLine256
  all_costsLine260)))

-- XXZ.Atlas.Debt264
theorem all_costsLine264 : Verified (rates codes remainder fees) 264 4 := scanned (by decide +kernel)

theorem all_costsLine268 : Verified (rates codes remainder fees) 268 4 := scanned (by decide +kernel)

theorem all_costsLine272 : Verified (rates codes remainder fees) 272 4 := scanned (by decide +kernel)

theorem all_costsLine276 : Verified (rates codes remainder fees) 276 4 := scanned (by decide +kernel)

theorem all_costsLine280 : Verified (rates codes remainder fees) 280 4 := scanned (by decide +kernel)

theorem all_costsLine284 : Verified (rates codes remainder fees) 284 4 := scanned (by decide +kernel)

theorem all_costsBlock264 : Verified (rates codes remainder fees) 264 24 :=
  (@Verified.join (rates codes remainder fees) 264 12 12
  (@Verified.join (rates codes remainder fees) 264 4 8
  all_costsLine264
  (@Verified.join (rates codes remainder fees) 268 4 4
  all_costsLine268
  all_costsLine272))
  (@Verified.join (rates codes remainder fees) 276 4 8
  all_costsLine276
  (@Verified.join (rates codes remainder fees) 280 4 4
  all_costsLine280
  all_costsLine284)))

-- XXZ.Atlas.Debt288
theorem all_costsLine288 : Verified (rates codes remainder fees) 288 4 := scanned (by decide +kernel)

theorem all_costsLine292 : Verified (rates codes remainder fees) 292 4 := scanned (by decide +kernel)

theorem all_costsLine296 : Verified (rates codes remainder fees) 296 4 := scanned (by decide +kernel)

theorem all_costsLine300 : Verified (rates codes remainder fees) 300 4 := scanned (by decide +kernel)

theorem all_costsLine304 : Verified (rates codes remainder fees) 304 4 := scanned (by decide +kernel)

theorem all_costsLine308 : Verified (rates codes remainder fees) 308 4 := scanned (by decide +kernel)

theorem all_costsBlock288 : Verified (rates codes remainder fees) 288 24 :=
  (@Verified.join (rates codes remainder fees) 288 12 12
  (@Verified.join (rates codes remainder fees) 288 4 8
  all_costsLine288
  (@Verified.join (rates codes remainder fees) 292 4 4
  all_costsLine292
  all_costsLine296))
  (@Verified.join (rates codes remainder fees) 300 4 8
  all_costsLine300
  (@Verified.join (rates codes remainder fees) 304 4 4
  all_costsLine304
  all_costsLine308)))

-- XXZ.Atlas.Debt312
theorem all_costsLine312 : Verified (rates codes remainder fees) 312 1 := scanned (by decide +kernel)

theorem all_costsBlock312 : Verified (rates codes remainder fees) 312 1 :=
  all_costsLine312

end XY.Square.Dots.Atlas.Singlet
