module

meta import Hubbard.NumWitness
public import Hubbard.Trial.Wing2

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 30000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Plane

open SquareBand.Film
def centre22 := quartet 32 3 11 L2p3
  (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (toggle 2 (tip 2 false) (initial 2)))


noncomputable def stage22ff : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (toggle 2 (tip 2 false) (initial 2))) false))
theorem stage22ff_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (toggle 2 (tip 2 false) (initial 2))) false) stage22ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage22ft : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (toggle 2 (tip 2 false) (initial 2))) true))
theorem stage22ft_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (toggle 2 (tip 2 false) (initial 2))) true) stage22ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage22tf : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (toggle 2 (tip 2 false) (initial 2))) false))
theorem stage22tf_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (toggle 2 (tip 2 false) (initial 2))) false) stage22tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage22tt : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (toggle 2 (tip 2 false) (initial 2))) true))
theorem stage22tt_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (toggle 2 (tip 2 false) (initial 2))) true) stage22tt := by
  unfold singleStage
  decide +kernel

def grid22 (a b : Bool) : Rows :=
  if a then (if b then stage22tt else stage22tf)
  else (if b then stage22ft else stage22ff)

theorem assembled22 :
    centre22 = combine 32 64 11 grid22 ∧
    approved 32 3 11 L2p3 (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (toggle 2 (tip 2 false) (initial 2))) = true := by
  unfold centre22
  rw [left2_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage22ff_ok
  · exact stage22ft_ok
  · exact stage22tf_ok
  · exact stage22tt_ok

noncomputable def plane22 : Rows := candidate(786432, combine 32 64 11 grid22)
theorem plane22_eq : centre22 = plane22 := by
  rw [assembled22.1]
  decide +kernel

theorem middle22 :
    Tape true false (leftPart table false 3) (leftHit table false false 3 (some 2))
      rho0 centre22 :=
  last_tape (a := (some 2)) tapeL2p3 tag1 (tag1.hit 2 (tip 2 false)) (by decide) (by decide) assembled22.2

def cross22 := contractRow 32 3 centre22 R2p3
theorem crossed22 :
    Accurate 3 cross22 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 3) (some 2)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle22 tapeR2p3
    (by decide) (by decide) rfl

noncomputable def piece22at0 : Rows := candidate(13312, batch plane22 right2 0 8)
theorem part22at0 : batch plane22 right2 0 8 = piece22at0 := by decide +kernel

noncomputable def piece22at8 : Rows := candidate(13312, batch plane22 right2 8 8)
theorem part22at8 : batch plane22 right2 8 8 = piece22at8 := by decide +kernel

noncomputable def piece22at16 : Rows := candidate(13312, batch plane22 right2 16 8)
theorem part22at16 : batch plane22 right2 16 8 = piece22at16 := by decide +kernel

noncomputable def piece22at24 : Rows := candidate(13312, batch plane22 right2 24 8)
theorem part22at24 : batch plane22 right2 24 8 = piece22at24 := by decide +kernel

noncomputable def piece22at32 : Rows := candidate(13312, batch plane22 right2 32 8)
theorem part22at32 : batch plane22 right2 32 8 = piece22at32 := by decide +kernel

noncomputable def piece22at40 : Rows := candidate(13312, batch plane22 right2 40 8)
theorem part22at40 : batch plane22 right2 40 8 = piece22at40 := by decide +kernel

noncomputable def piece22at48 : Rows := candidate(13312, batch plane22 right2 48 8)
theorem part22at48 : batch plane22 right2 48 8 = piece22at48 := by decide +kernel

noncomputable def piece22at56 : Rows := candidate(13312, batch plane22 right2 56 8)
theorem part22at56 : batch plane22 right2 56 8 = piece22at56 := by decide +kernel

noncomputable def piece22at64 : Rows := candidate(13312, batch plane22 right2 64 8)
theorem part22at64 : batch plane22 right2 64 8 = piece22at64 := by decide +kernel

noncomputable def piece22at72 : Rows := candidate(13312, batch plane22 right2 72 8)
theorem part22at72 : batch plane22 right2 72 8 = piece22at72 := by decide +kernel

noncomputable def piece22at80 : Rows := candidate(13312, batch plane22 right2 80 8)
theorem part22at80 : batch plane22 right2 80 8 = piece22at80 := by decide +kernel

noncomputable def piece22at88 : Rows := candidate(13312, batch plane22 right2 88 8)
theorem part22at88 : batch plane22 right2 88 8 = piece22at88 := by decide +kernel

noncomputable def piece22at96 : Rows := candidate(13312, batch plane22 right2 96 8)
theorem part22at96 : batch plane22 right2 96 8 = piece22at96 := by decide +kernel

noncomputable def piece22at104 : Rows := candidate(13312, batch plane22 right2 104 8)
theorem part22at104 : batch plane22 right2 104 8 = piece22at104 := by decide +kernel

noncomputable def piece22at112 : Rows := candidate(13312, batch plane22 right2 112 8)
theorem part22at112 : batch plane22 right2 112 8 = piece22at112 := by decide +kernel

noncomputable def piece22at120 : Rows := candidate(13312, batch plane22 right2 120 8)
theorem part22at120 : batch plane22 right2 120 8 = piece22at120 := by decide +kernel

noncomputable def piece22at128 : Rows := candidate(13312, batch plane22 right2 128 8)
theorem part22at128 : batch plane22 right2 128 8 = piece22at128 := by decide +kernel

noncomputable def piece22at136 : Rows := candidate(13312, batch plane22 right2 136 8)
theorem part22at136 : batch plane22 right2 136 8 = piece22at136 := by decide +kernel

noncomputable def piece22at144 : Rows := candidate(13312, batch plane22 right2 144 8)
theorem part22at144 : batch plane22 right2 144 8 = piece22at144 := by decide +kernel

noncomputable def piece22at152 : Rows := candidate(13312, batch plane22 right2 152 8)
theorem part22at152 : batch plane22 right2 152 8 = piece22at152 := by decide +kernel

noncomputable def piece22at160 : Rows := candidate(13312, batch plane22 right2 160 8)
theorem part22at160 : batch plane22 right2 160 8 = piece22at160 := by decide +kernel

noncomputable def piece22at168 : Rows := candidate(13312, batch plane22 right2 168 8)
theorem part22at168 : batch plane22 right2 168 8 = piece22at168 := by decide +kernel

noncomputable def piece22at176 : Rows := candidate(13312, batch plane22 right2 176 8)
theorem part22at176 : batch plane22 right2 176 8 = piece22at176 := by decide +kernel

noncomputable def piece22at184 : Rows := candidate(13312, batch plane22 right2 184 8)
theorem part22at184 : batch plane22 right2 184 8 = piece22at184 := by decide +kernel

noncomputable def piece22at192 : Rows := candidate(13312, batch plane22 right2 192 8)
theorem part22at192 : batch plane22 right2 192 8 = piece22at192 := by decide +kernel

noncomputable def piece22at200 : Rows := candidate(13312, batch plane22 right2 200 8)
theorem part22at200 : batch plane22 right2 200 8 = piece22at200 := by decide +kernel

noncomputable def piece22at208 : Rows := candidate(13312, batch plane22 right2 208 8)
theorem part22at208 : batch plane22 right2 208 8 = piece22at208 := by decide +kernel

noncomputable def piece22at216 : Rows := candidate(13312, batch plane22 right2 216 8)
theorem part22at216 : batch plane22 right2 216 8 = piece22at216 := by decide +kernel

noncomputable def piece22at224 : Rows := candidate(13312, batch plane22 right2 224 8)
theorem part22at224 : batch plane22 right2 224 8 = piece22at224 := by decide +kernel

noncomputable def piece22at232 : Rows := candidate(13312, batch plane22 right2 232 8)
theorem part22at232 : batch plane22 right2 232 8 = piece22at232 := by decide +kernel

noncomputable def piece22at240 : Rows := candidate(13312, batch plane22 right2 240 8)
theorem part22at240 : batch plane22 right2 240 8 = piece22at240 := by decide +kernel

noncomputable def piece22at248 : Rows := candidate(13312, batch plane22 right2 248 8)
theorem part22at248 : batch plane22 right2 248 8 = piece22at248 := by decide +kernel

def ordered22 : Rows := (((((piece22at0 ++ piece22at8) ++ (piece22at16 ++ piece22at24)) ++ ((piece22at32 ++ piece22at40) ++ (piece22at48 ++ piece22at56))) ++ (((piece22at64 ++ piece22at72) ++ (piece22at80 ++ piece22at88)) ++ ((piece22at96 ++ piece22at104) ++ (piece22at112 ++ piece22at120)))) ++ ((((piece22at128 ++ piece22at136) ++ (piece22at144 ++ piece22at152)) ++ ((piece22at160 ++ piece22at168) ++ (piece22at176 ++ piece22at184))) ++ (((piece22at192 ++ piece22at200) ++ (piece22at208 ++ piece22at216)) ++ ((piece22at224 ++ piece22at232) ++ (piece22at240 ++ piece22at248)))))

theorem done22 : cross22 = permute 3 ordered22 := by
  unfold cross22
  rw [plane22_eq]
  exact contract_batches right2_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part22at0
    part22at8)
    (@batch_join _ _ _ _ 16 8 8
    part22at16
    part22at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part22at32
    part22at40)
    (@batch_join _ _ _ _ 48 8 8
    part22at48
    part22at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part22at64
    part22at72)
    (@batch_join _ _ _ _ 80 8 8
    part22at80
    part22at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part22at96
    part22at104)
    (@batch_join _ _ _ _ 112 8 8
    part22at112
    part22at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part22at128
    part22at136)
    (@batch_join _ _ _ _ 144 8 8
    part22at144
    part22at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part22at160
    part22at168)
    (@batch_join _ _ _ _ 176 8 8
    part22at176
    part22at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part22at192
    part22at200)
    (@batch_join _ _ _ _ 208 8 8
    part22at208
    part22at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part22at224
    part22at232)
    (@batch_join _ _ _ _ 240 8 8
    part22at240
    part22at248)))))

noncomputable def bill22 : Rows := candidate(26624, permute 3 ordered22)
theorem bill22_eq : cross22 = bill22 := by
  rw [done22]
  decide +kernel

theorem pay22 :
    charge 128 cross22 u2 q22 = 379470309507828457879475690660101977335518057227418851434666816642456839635193248077052869014380 := by
  rw [bill22_eq]
  decide +kernel

end SquareBand.Input.Plane
