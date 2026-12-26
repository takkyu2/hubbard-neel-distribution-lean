module

meta import Hubbard.NumWitness
public import Hubbard.Trial.Wing1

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
def centre12 := quartet 32 3 11 L1p3
  (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (toggle 2 (tip 2 true) (initial 2)))


noncomputable def stage12ff : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (toggle 2 (tip 2 true) (initial 2))) false))
theorem stage12ff_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (toggle 2 (tip 2 true) (initial 2))) false) stage12ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage12ft : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (toggle 2 (tip 2 true) (initial 2))) true))
theorem stage12ft_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (toggle 2 (tip 2 true) (initial 2))) true) stage12ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage12tf : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (toggle 2 (tip 2 true) (initial 2))) false))
theorem stage12tf_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (toggle 2 (tip 2 true) (initial 2))) false) stage12tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage12tt : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (toggle 2 (tip 2 true) (initial 2))) true))
theorem stage12tt_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (toggle 2 (tip 2 true) (initial 2))) true) stage12tt := by
  unfold singleStage
  decide +kernel

def grid12 (a b : Bool) : Rows :=
  if a then (if b then stage12tt else stage12tf)
  else (if b then stage12ft else stage12ff)

theorem assembled12 :
    centre12 = combine 32 64 11 grid12 ∧
    approved 32 3 11 L1p3 (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (toggle 2 (tip 2 true) (initial 2))) = true := by
  unfold centre12
  rw [left1_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage12ff_ok
  · exact stage12ft_ok
  · exact stage12tf_ok
  · exact stage12tt_ok

noncomputable def plane12 : Rows := candidate(786432, combine 32 64 11 grid12)
theorem plane12_eq : centre12 = plane12 := by
  rw [assembled12.1]
  decide +kernel

theorem middle12 :
    Tape true true (leftPart table true 3) (leftHit table true true 3 (some 2))
      rho1 centre12 :=
  last_tape (a := (some 2)) tapeL1p3 tag0 (tag0.hit 2 (tip 2 true)) (by decide) (by decide) assembled12.2

def cross12 := contractRow 32 3 centre12 R1p3
theorem crossed12 :
    Accurate 3 cross12 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 3) (some 2)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle12 tapeR1p3
    (by decide) (by decide) rfl

noncomputable def piece12at0 : Rows := candidate(13312, batch plane12 right1 0 8)
theorem part12at0 : batch plane12 right1 0 8 = piece12at0 := by decide +kernel

noncomputable def piece12at8 : Rows := candidate(13312, batch plane12 right1 8 8)
theorem part12at8 : batch plane12 right1 8 8 = piece12at8 := by decide +kernel

noncomputable def piece12at16 : Rows := candidate(13312, batch plane12 right1 16 8)
theorem part12at16 : batch plane12 right1 16 8 = piece12at16 := by decide +kernel

noncomputable def piece12at24 : Rows := candidate(13312, batch plane12 right1 24 8)
theorem part12at24 : batch plane12 right1 24 8 = piece12at24 := by decide +kernel

noncomputable def piece12at32 : Rows := candidate(13312, batch plane12 right1 32 8)
theorem part12at32 : batch plane12 right1 32 8 = piece12at32 := by decide +kernel

noncomputable def piece12at40 : Rows := candidate(13312, batch plane12 right1 40 8)
theorem part12at40 : batch plane12 right1 40 8 = piece12at40 := by decide +kernel

noncomputable def piece12at48 : Rows := candidate(13312, batch plane12 right1 48 8)
theorem part12at48 : batch plane12 right1 48 8 = piece12at48 := by decide +kernel

noncomputable def piece12at56 : Rows := candidate(13312, batch plane12 right1 56 8)
theorem part12at56 : batch plane12 right1 56 8 = piece12at56 := by decide +kernel

noncomputable def piece12at64 : Rows := candidate(13312, batch plane12 right1 64 8)
theorem part12at64 : batch plane12 right1 64 8 = piece12at64 := by decide +kernel

noncomputable def piece12at72 : Rows := candidate(13312, batch plane12 right1 72 8)
theorem part12at72 : batch plane12 right1 72 8 = piece12at72 := by decide +kernel

noncomputable def piece12at80 : Rows := candidate(13312, batch plane12 right1 80 8)
theorem part12at80 : batch plane12 right1 80 8 = piece12at80 := by decide +kernel

noncomputable def piece12at88 : Rows := candidate(13312, batch plane12 right1 88 8)
theorem part12at88 : batch plane12 right1 88 8 = piece12at88 := by decide +kernel

noncomputable def piece12at96 : Rows := candidate(13312, batch plane12 right1 96 8)
theorem part12at96 : batch plane12 right1 96 8 = piece12at96 := by decide +kernel

noncomputable def piece12at104 : Rows := candidate(13312, batch plane12 right1 104 8)
theorem part12at104 : batch plane12 right1 104 8 = piece12at104 := by decide +kernel

noncomputable def piece12at112 : Rows := candidate(13312, batch plane12 right1 112 8)
theorem part12at112 : batch plane12 right1 112 8 = piece12at112 := by decide +kernel

noncomputable def piece12at120 : Rows := candidate(13312, batch plane12 right1 120 8)
theorem part12at120 : batch plane12 right1 120 8 = piece12at120 := by decide +kernel

noncomputable def piece12at128 : Rows := candidate(13312, batch plane12 right1 128 8)
theorem part12at128 : batch plane12 right1 128 8 = piece12at128 := by decide +kernel

noncomputable def piece12at136 : Rows := candidate(13312, batch plane12 right1 136 8)
theorem part12at136 : batch plane12 right1 136 8 = piece12at136 := by decide +kernel

noncomputable def piece12at144 : Rows := candidate(13312, batch plane12 right1 144 8)
theorem part12at144 : batch plane12 right1 144 8 = piece12at144 := by decide +kernel

noncomputable def piece12at152 : Rows := candidate(13312, batch plane12 right1 152 8)
theorem part12at152 : batch plane12 right1 152 8 = piece12at152 := by decide +kernel

noncomputable def piece12at160 : Rows := candidate(13312, batch plane12 right1 160 8)
theorem part12at160 : batch plane12 right1 160 8 = piece12at160 := by decide +kernel

noncomputable def piece12at168 : Rows := candidate(13312, batch plane12 right1 168 8)
theorem part12at168 : batch plane12 right1 168 8 = piece12at168 := by decide +kernel

noncomputable def piece12at176 : Rows := candidate(13312, batch plane12 right1 176 8)
theorem part12at176 : batch plane12 right1 176 8 = piece12at176 := by decide +kernel

noncomputable def piece12at184 : Rows := candidate(13312, batch plane12 right1 184 8)
theorem part12at184 : batch plane12 right1 184 8 = piece12at184 := by decide +kernel

noncomputable def piece12at192 : Rows := candidate(13312, batch plane12 right1 192 8)
theorem part12at192 : batch plane12 right1 192 8 = piece12at192 := by decide +kernel

noncomputable def piece12at200 : Rows := candidate(13312, batch plane12 right1 200 8)
theorem part12at200 : batch plane12 right1 200 8 = piece12at200 := by decide +kernel

noncomputable def piece12at208 : Rows := candidate(13312, batch plane12 right1 208 8)
theorem part12at208 : batch plane12 right1 208 8 = piece12at208 := by decide +kernel

noncomputable def piece12at216 : Rows := candidate(13312, batch plane12 right1 216 8)
theorem part12at216 : batch plane12 right1 216 8 = piece12at216 := by decide +kernel

noncomputable def piece12at224 : Rows := candidate(13312, batch plane12 right1 224 8)
theorem part12at224 : batch plane12 right1 224 8 = piece12at224 := by decide +kernel

noncomputable def piece12at232 : Rows := candidate(13312, batch plane12 right1 232 8)
theorem part12at232 : batch plane12 right1 232 8 = piece12at232 := by decide +kernel

noncomputable def piece12at240 : Rows := candidate(13312, batch plane12 right1 240 8)
theorem part12at240 : batch plane12 right1 240 8 = piece12at240 := by decide +kernel

noncomputable def piece12at248 : Rows := candidate(13312, batch plane12 right1 248 8)
theorem part12at248 : batch plane12 right1 248 8 = piece12at248 := by decide +kernel

def ordered12 : Rows := (((((piece12at0 ++ piece12at8) ++ (piece12at16 ++ piece12at24)) ++ ((piece12at32 ++ piece12at40) ++ (piece12at48 ++ piece12at56))) ++ (((piece12at64 ++ piece12at72) ++ (piece12at80 ++ piece12at88)) ++ ((piece12at96 ++ piece12at104) ++ (piece12at112 ++ piece12at120)))) ++ ((((piece12at128 ++ piece12at136) ++ (piece12at144 ++ piece12at152)) ++ ((piece12at160 ++ piece12at168) ++ (piece12at176 ++ piece12at184))) ++ (((piece12at192 ++ piece12at200) ++ (piece12at208 ++ piece12at216)) ++ ((piece12at224 ++ piece12at232) ++ (piece12at240 ++ piece12at248)))))

theorem done12 : cross12 = permute 3 ordered12 := by
  unfold cross12
  rw [plane12_eq]
  exact contract_batches right1_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part12at0
    part12at8)
    (@batch_join _ _ _ _ 16 8 8
    part12at16
    part12at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part12at32
    part12at40)
    (@batch_join _ _ _ _ 48 8 8
    part12at48
    part12at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part12at64
    part12at72)
    (@batch_join _ _ _ _ 80 8 8
    part12at80
    part12at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part12at96
    part12at104)
    (@batch_join _ _ _ _ 112 8 8
    part12at112
    part12at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part12at128
    part12at136)
    (@batch_join _ _ _ _ 144 8 8
    part12at144
    part12at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part12at160
    part12at168)
    (@batch_join _ _ _ _ 176 8 8
    part12at176
    part12at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part12at192
    part12at200)
    (@batch_join _ _ _ _ 208 8 8
    part12at208
    part12at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part12at224
    part12at232)
    (@batch_join _ _ _ _ 240 8 8
    part12at240
    part12at248)))))

noncomputable def bill12 : Rows := candidate(26624, permute 3 ordered12)
theorem bill12_eq : cross12 = bill12 := by
  rw [done12]
  decide +kernel

theorem pay12 :
    charge 128 cross12 u1 q12 = 379792051505446889252502092612306419815288718999822594757092097186392911120149028559998025314304 := by
  rw [bill12_eq]
  decide +kernel

end SquareBand.Input.Plane
