module

public import XXZ.AtlasStation

@[expose] public section
noncomputable section

namespace XY.Square.Dots.Atlas.Singlet

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

-- XXZ.Atlas.ModesWall
noncomputable def Wall : Family := [⟨.half false,⟨44,94,17,[⟨17,44,0⟩]⟩,5,0,[1,1],4⟩,⟨.half true,⟨41,87,15,[⟨15,41,0⟩]⟩,4,1,[1,-1],4⟩]

theorem certWall : Certified Wall := certified (by decide +kernel)

noncomputable def WallZero0 : ℕ := 0x8000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000800000000008000000000080000000000

noncomputable def WallZero1 : ℕ := 0x4000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000

end XY.Square.Dots.Atlas.Singlet
