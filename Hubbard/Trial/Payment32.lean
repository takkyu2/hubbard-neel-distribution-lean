module

meta import Hubbard.NumWitness
public import Hubbard.Trial.Wing3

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
def centre32 := quartet 32 3 11 L3p3
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (toggle 2 (tip 2 true) (initial 2)))


noncomputable def stage32ff : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (toggle 2 (tip 2 true) (initial 2))) false))
theorem stage32ff_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (toggle 2 (tip 2 true) (initial 2))) false) stage32ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage32ft : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (toggle 2 (tip 2 true) (initial 2))) true))
theorem stage32ft_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (toggle 2 (tip 2 true) (initial 2))) true) stage32ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage32tf : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (toggle 2 (tip 2 true) (initial 2))) false))
theorem stage32tf_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (toggle 2 (tip 2 true) (initial 2))) false) stage32tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage32tt : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (toggle 2 (tip 2 true) (initial 2))) true))
theorem stage32tt_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (toggle 2 (tip 2 true) (initial 2))) true) stage32tt := by
  unfold singleStage
  decide +kernel

def grid32 (a b : Bool) : Rows :=
  if a then (if b then stage32tt else stage32tf)
  else (if b then stage32ft else stage32ff)

theorem assembled32 :
    centre32 = combine 32 64 11 grid32 ∧
    approved 32 3 11 L3p3 (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (toggle 2 (tip 2 true) (initial 2))) = true := by
  unfold centre32
  rw [left3_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage32ff_ok
  · exact stage32ft_ok
  · exact stage32tf_ok
  · exact stage32tt_ok

noncomputable def plane32 : Rows := candidate(786432, combine 32 64 11 grid32)
theorem plane32_eq : centre32 = plane32 := by
  rw [assembled32.1]
  decide +kernel

theorem middle32 :
    Tape true true (leftPart table false 3) (leftHit table false true 3 (some 2))
      rho0 centre32 :=
  last_tape (a := (some 2)) tapeL3p3 tag1 (tag1.hit 2 (tip 2 true)) (by decide) (by decide) assembled32.2

def cross32 := contractRow 32 3 centre32 R3p3
theorem crossed32 :
    Accurate 3 cross32 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 3) (some 2)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle32 tapeR3p3
    (by decide) (by decide) rfl

noncomputable def piece32at0 : Rows := candidate(13312, batch plane32 right3 0 8)
theorem part32at0 : batch plane32 right3 0 8 = piece32at0 := by decide +kernel

noncomputable def piece32at8 : Rows := candidate(13312, batch plane32 right3 8 8)
theorem part32at8 : batch plane32 right3 8 8 = piece32at8 := by decide +kernel

noncomputable def piece32at16 : Rows := candidate(13312, batch plane32 right3 16 8)
theorem part32at16 : batch plane32 right3 16 8 = piece32at16 := by decide +kernel

noncomputable def piece32at24 : Rows := candidate(13312, batch plane32 right3 24 8)
theorem part32at24 : batch plane32 right3 24 8 = piece32at24 := by decide +kernel

noncomputable def piece32at32 : Rows := candidate(13312, batch plane32 right3 32 8)
theorem part32at32 : batch plane32 right3 32 8 = piece32at32 := by decide +kernel

noncomputable def piece32at40 : Rows := candidate(13312, batch plane32 right3 40 8)
theorem part32at40 : batch plane32 right3 40 8 = piece32at40 := by decide +kernel

noncomputable def piece32at48 : Rows := candidate(13312, batch plane32 right3 48 8)
theorem part32at48 : batch plane32 right3 48 8 = piece32at48 := by decide +kernel

noncomputable def piece32at56 : Rows := candidate(13312, batch plane32 right3 56 8)
theorem part32at56 : batch plane32 right3 56 8 = piece32at56 := by decide +kernel

noncomputable def piece32at64 : Rows := candidate(13312, batch plane32 right3 64 8)
theorem part32at64 : batch plane32 right3 64 8 = piece32at64 := by decide +kernel

noncomputable def piece32at72 : Rows := candidate(13312, batch plane32 right3 72 8)
theorem part32at72 : batch plane32 right3 72 8 = piece32at72 := by decide +kernel

noncomputable def piece32at80 : Rows := candidate(13312, batch plane32 right3 80 8)
theorem part32at80 : batch plane32 right3 80 8 = piece32at80 := by decide +kernel

noncomputable def piece32at88 : Rows := candidate(13312, batch plane32 right3 88 8)
theorem part32at88 : batch plane32 right3 88 8 = piece32at88 := by decide +kernel

noncomputable def piece32at96 : Rows := candidate(13312, batch plane32 right3 96 8)
theorem part32at96 : batch plane32 right3 96 8 = piece32at96 := by decide +kernel

noncomputable def piece32at104 : Rows := candidate(13312, batch plane32 right3 104 8)
theorem part32at104 : batch plane32 right3 104 8 = piece32at104 := by decide +kernel

noncomputable def piece32at112 : Rows := candidate(13312, batch plane32 right3 112 8)
theorem part32at112 : batch plane32 right3 112 8 = piece32at112 := by decide +kernel

noncomputable def piece32at120 : Rows := candidate(13312, batch plane32 right3 120 8)
theorem part32at120 : batch plane32 right3 120 8 = piece32at120 := by decide +kernel

noncomputable def piece32at128 : Rows := candidate(13312, batch plane32 right3 128 8)
theorem part32at128 : batch plane32 right3 128 8 = piece32at128 := by decide +kernel

noncomputable def piece32at136 : Rows := candidate(13312, batch plane32 right3 136 8)
theorem part32at136 : batch plane32 right3 136 8 = piece32at136 := by decide +kernel

noncomputable def piece32at144 : Rows := candidate(13312, batch plane32 right3 144 8)
theorem part32at144 : batch plane32 right3 144 8 = piece32at144 := by decide +kernel

noncomputable def piece32at152 : Rows := candidate(13312, batch plane32 right3 152 8)
theorem part32at152 : batch plane32 right3 152 8 = piece32at152 := by decide +kernel

noncomputable def piece32at160 : Rows := candidate(13312, batch plane32 right3 160 8)
theorem part32at160 : batch plane32 right3 160 8 = piece32at160 := by decide +kernel

noncomputable def piece32at168 : Rows := candidate(13312, batch plane32 right3 168 8)
theorem part32at168 : batch plane32 right3 168 8 = piece32at168 := by decide +kernel

noncomputable def piece32at176 : Rows := candidate(13312, batch plane32 right3 176 8)
theorem part32at176 : batch plane32 right3 176 8 = piece32at176 := by decide +kernel

noncomputable def piece32at184 : Rows := candidate(13312, batch plane32 right3 184 8)
theorem part32at184 : batch plane32 right3 184 8 = piece32at184 := by decide +kernel

noncomputable def piece32at192 : Rows := candidate(13312, batch plane32 right3 192 8)
theorem part32at192 : batch plane32 right3 192 8 = piece32at192 := by decide +kernel

noncomputable def piece32at200 : Rows := candidate(13312, batch plane32 right3 200 8)
theorem part32at200 : batch plane32 right3 200 8 = piece32at200 := by decide +kernel

noncomputable def piece32at208 : Rows := candidate(13312, batch plane32 right3 208 8)
theorem part32at208 : batch plane32 right3 208 8 = piece32at208 := by decide +kernel

noncomputable def piece32at216 : Rows := candidate(13312, batch plane32 right3 216 8)
theorem part32at216 : batch plane32 right3 216 8 = piece32at216 := by decide +kernel

noncomputable def piece32at224 : Rows := candidate(13312, batch plane32 right3 224 8)
theorem part32at224 : batch plane32 right3 224 8 = piece32at224 := by decide +kernel

noncomputable def piece32at232 : Rows := candidate(13312, batch plane32 right3 232 8)
theorem part32at232 : batch plane32 right3 232 8 = piece32at232 := by decide +kernel

noncomputable def piece32at240 : Rows := candidate(13312, batch plane32 right3 240 8)
theorem part32at240 : batch plane32 right3 240 8 = piece32at240 := by decide +kernel

noncomputable def piece32at248 : Rows := candidate(13312, batch plane32 right3 248 8)
theorem part32at248 : batch plane32 right3 248 8 = piece32at248 := by decide +kernel

def ordered32 : Rows := (((((piece32at0 ++ piece32at8) ++ (piece32at16 ++ piece32at24)) ++ ((piece32at32 ++ piece32at40) ++ (piece32at48 ++ piece32at56))) ++ (((piece32at64 ++ piece32at72) ++ (piece32at80 ++ piece32at88)) ++ ((piece32at96 ++ piece32at104) ++ (piece32at112 ++ piece32at120)))) ++ ((((piece32at128 ++ piece32at136) ++ (piece32at144 ++ piece32at152)) ++ ((piece32at160 ++ piece32at168) ++ (piece32at176 ++ piece32at184))) ++ (((piece32at192 ++ piece32at200) ++ (piece32at208 ++ piece32at216)) ++ ((piece32at224 ++ piece32at232) ++ (piece32at240 ++ piece32at248)))))

theorem done32 : cross32 = permute 3 ordered32 := by
  unfold cross32
  rw [plane32_eq]
  exact contract_batches right3_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part32at0
    part32at8)
    (@batch_join _ _ _ _ 16 8 8
    part32at16
    part32at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part32at32
    part32at40)
    (@batch_join _ _ _ _ 48 8 8
    part32at48
    part32at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part32at64
    part32at72)
    (@batch_join _ _ _ _ 80 8 8
    part32at80
    part32at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part32at96
    part32at104)
    (@batch_join _ _ _ _ 112 8 8
    part32at112
    part32at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part32at128
    part32at136)
    (@batch_join _ _ _ _ 144 8 8
    part32at144
    part32at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part32at160
    part32at168)
    (@batch_join _ _ _ _ 176 8 8
    part32at176
    part32at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part32at192
    part32at200)
    (@batch_join _ _ _ _ 208 8 8
    part32at208
    part32at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part32at224
    part32at232)
    (@batch_join _ _ _ _ 240 8 8
    part32at240
    part32at248)))))

noncomputable def bill32 : Rows := candidate(26624, permute 3 ordered32)
theorem bill32_eq : cross32 = bill32 := by
  rw [done32]
  decide +kernel

theorem pay32 :
    charge 128 cross32 u3 q32 = 379792910773660454971408512993047852007838555970732564226257123089418827585594205764310684475058 := by
  rw [bill32_eq]
  decide +kernel

end SquareBand.Input.Plane
