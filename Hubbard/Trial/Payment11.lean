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
def centre11 := quartet 32 3 11 L1p3
  (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (toggle 1 (tip 2 true) (initial 2)))


noncomputable def stage11ff : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (toggle 1 (tip 2 true) (initial 2))) false))
theorem stage11ff_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (toggle 1 (tip 2 true) (initial 2))) false) stage11ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage11ft : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (toggle 1 (tip 2 true) (initial 2))) true))
theorem stage11ft_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (toggle 1 (tip 2 true) (initial 2))) true) stage11ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage11tf : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (toggle 1 (tip 2 true) (initial 2))) false))
theorem stage11tf_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (toggle 1 (tip 2 true) (initial 2))) false) stage11tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage11tt : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (toggle 1 (tip 2 true) (initial 2))) true))
theorem stage11tt_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (toggle 1 (tip 2 true) (initial 2))) true) stage11tt := by
  unfold singleStage
  decide +kernel

def grid11 (a b : Bool) : Rows :=
  if a then (if b then stage11tt else stage11tf)
  else (if b then stage11ft else stage11ff)

theorem assembled11 :
    centre11 = combine 32 64 11 grid11 ∧
    approved 32 3 11 L1p3 (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (toggle 1 (tip 2 true) (initial 2))) = true := by
  unfold centre11
  rw [left1_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage11ff_ok
  · exact stage11ft_ok
  · exact stage11tf_ok
  · exact stage11tt_ok

noncomputable def plane11 : Rows := candidate(786432, combine 32 64 11 grid11)
theorem plane11_eq : centre11 = plane11 := by
  rw [assembled11.1]
  decide +kernel

theorem middle11 :
    Tape true true (leftPart table true 3) (leftHit table true true 3 (some 1))
      rho1 centre11 :=
  last_tape (a := (some 1)) tapeL1p3 tag0 (tag0.hit 1 (tip 2 true)) (by decide) (by decide) assembled11.2

def cross11 := contractRow 32 3 centre11 R1p3
theorem crossed11 :
    Accurate 3 cross11 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 3) (some 1)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle11 tapeR1p3
    (by decide) (by decide) rfl

noncomputable def piece11at0 : Rows := candidate(13312, batch plane11 right1 0 8)
theorem part11at0 : batch plane11 right1 0 8 = piece11at0 := by decide +kernel

noncomputable def piece11at8 : Rows := candidate(13312, batch plane11 right1 8 8)
theorem part11at8 : batch plane11 right1 8 8 = piece11at8 := by decide +kernel

noncomputable def piece11at16 : Rows := candidate(13312, batch plane11 right1 16 8)
theorem part11at16 : batch plane11 right1 16 8 = piece11at16 := by decide +kernel

noncomputable def piece11at24 : Rows := candidate(13312, batch plane11 right1 24 8)
theorem part11at24 : batch plane11 right1 24 8 = piece11at24 := by decide +kernel

noncomputable def piece11at32 : Rows := candidate(13312, batch plane11 right1 32 8)
theorem part11at32 : batch plane11 right1 32 8 = piece11at32 := by decide +kernel

noncomputable def piece11at40 : Rows := candidate(13312, batch plane11 right1 40 8)
theorem part11at40 : batch plane11 right1 40 8 = piece11at40 := by decide +kernel

noncomputable def piece11at48 : Rows := candidate(13312, batch plane11 right1 48 8)
theorem part11at48 : batch plane11 right1 48 8 = piece11at48 := by decide +kernel

noncomputable def piece11at56 : Rows := candidate(13312, batch plane11 right1 56 8)
theorem part11at56 : batch plane11 right1 56 8 = piece11at56 := by decide +kernel

noncomputable def piece11at64 : Rows := candidate(13312, batch plane11 right1 64 8)
theorem part11at64 : batch plane11 right1 64 8 = piece11at64 := by decide +kernel

noncomputable def piece11at72 : Rows := candidate(13312, batch plane11 right1 72 8)
theorem part11at72 : batch plane11 right1 72 8 = piece11at72 := by decide +kernel

noncomputable def piece11at80 : Rows := candidate(13312, batch plane11 right1 80 8)
theorem part11at80 : batch plane11 right1 80 8 = piece11at80 := by decide +kernel

noncomputable def piece11at88 : Rows := candidate(13312, batch plane11 right1 88 8)
theorem part11at88 : batch plane11 right1 88 8 = piece11at88 := by decide +kernel

noncomputable def piece11at96 : Rows := candidate(13312, batch plane11 right1 96 8)
theorem part11at96 : batch plane11 right1 96 8 = piece11at96 := by decide +kernel

noncomputable def piece11at104 : Rows := candidate(13312, batch plane11 right1 104 8)
theorem part11at104 : batch plane11 right1 104 8 = piece11at104 := by decide +kernel

noncomputable def piece11at112 : Rows := candidate(13312, batch plane11 right1 112 8)
theorem part11at112 : batch plane11 right1 112 8 = piece11at112 := by decide +kernel

noncomputable def piece11at120 : Rows := candidate(13312, batch plane11 right1 120 8)
theorem part11at120 : batch plane11 right1 120 8 = piece11at120 := by decide +kernel

noncomputable def piece11at128 : Rows := candidate(13312, batch plane11 right1 128 8)
theorem part11at128 : batch plane11 right1 128 8 = piece11at128 := by decide +kernel

noncomputable def piece11at136 : Rows := candidate(13312, batch plane11 right1 136 8)
theorem part11at136 : batch plane11 right1 136 8 = piece11at136 := by decide +kernel

noncomputable def piece11at144 : Rows := candidate(13312, batch plane11 right1 144 8)
theorem part11at144 : batch plane11 right1 144 8 = piece11at144 := by decide +kernel

noncomputable def piece11at152 : Rows := candidate(13312, batch plane11 right1 152 8)
theorem part11at152 : batch plane11 right1 152 8 = piece11at152 := by decide +kernel

noncomputable def piece11at160 : Rows := candidate(13312, batch plane11 right1 160 8)
theorem part11at160 : batch plane11 right1 160 8 = piece11at160 := by decide +kernel

noncomputable def piece11at168 : Rows := candidate(13312, batch plane11 right1 168 8)
theorem part11at168 : batch plane11 right1 168 8 = piece11at168 := by decide +kernel

noncomputable def piece11at176 : Rows := candidate(13312, batch plane11 right1 176 8)
theorem part11at176 : batch plane11 right1 176 8 = piece11at176 := by decide +kernel

noncomputable def piece11at184 : Rows := candidate(13312, batch plane11 right1 184 8)
theorem part11at184 : batch plane11 right1 184 8 = piece11at184 := by decide +kernel

noncomputable def piece11at192 : Rows := candidate(13312, batch plane11 right1 192 8)
theorem part11at192 : batch plane11 right1 192 8 = piece11at192 := by decide +kernel

noncomputable def piece11at200 : Rows := candidate(13312, batch plane11 right1 200 8)
theorem part11at200 : batch plane11 right1 200 8 = piece11at200 := by decide +kernel

noncomputable def piece11at208 : Rows := candidate(13312, batch plane11 right1 208 8)
theorem part11at208 : batch plane11 right1 208 8 = piece11at208 := by decide +kernel

noncomputable def piece11at216 : Rows := candidate(13312, batch plane11 right1 216 8)
theorem part11at216 : batch plane11 right1 216 8 = piece11at216 := by decide +kernel

noncomputable def piece11at224 : Rows := candidate(13312, batch plane11 right1 224 8)
theorem part11at224 : batch plane11 right1 224 8 = piece11at224 := by decide +kernel

noncomputable def piece11at232 : Rows := candidate(13312, batch plane11 right1 232 8)
theorem part11at232 : batch plane11 right1 232 8 = piece11at232 := by decide +kernel

noncomputable def piece11at240 : Rows := candidate(13312, batch plane11 right1 240 8)
theorem part11at240 : batch plane11 right1 240 8 = piece11at240 := by decide +kernel

noncomputable def piece11at248 : Rows := candidate(13312, batch plane11 right1 248 8)
theorem part11at248 : batch plane11 right1 248 8 = piece11at248 := by decide +kernel

def ordered11 : Rows := (((((piece11at0 ++ piece11at8) ++ (piece11at16 ++ piece11at24)) ++ ((piece11at32 ++ piece11at40) ++ (piece11at48 ++ piece11at56))) ++ (((piece11at64 ++ piece11at72) ++ (piece11at80 ++ piece11at88)) ++ ((piece11at96 ++ piece11at104) ++ (piece11at112 ++ piece11at120)))) ++ ((((piece11at128 ++ piece11at136) ++ (piece11at144 ++ piece11at152)) ++ ((piece11at160 ++ piece11at168) ++ (piece11at176 ++ piece11at184))) ++ (((piece11at192 ++ piece11at200) ++ (piece11at208 ++ piece11at216)) ++ ((piece11at224 ++ piece11at232) ++ (piece11at240 ++ piece11at248)))))

theorem done11 : cross11 = permute 3 ordered11 := by
  unfold cross11
  rw [plane11_eq]
  exact contract_batches right1_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part11at0
    part11at8)
    (@batch_join _ _ _ _ 16 8 8
    part11at16
    part11at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part11at32
    part11at40)
    (@batch_join _ _ _ _ 48 8 8
    part11at48
    part11at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part11at64
    part11at72)
    (@batch_join _ _ _ _ 80 8 8
    part11at80
    part11at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part11at96
    part11at104)
    (@batch_join _ _ _ _ 112 8 8
    part11at112
    part11at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part11at128
    part11at136)
    (@batch_join _ _ _ _ 144 8 8
    part11at144
    part11at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part11at160
    part11at168)
    (@batch_join _ _ _ _ 176 8 8
    part11at176
    part11at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part11at192
    part11at200)
    (@batch_join _ _ _ _ 208 8 8
    part11at208
    part11at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part11at224
    part11at232)
    (@batch_join _ _ _ _ 240 8 8
    part11at240
    part11at248)))))

noncomputable def bill11 : Rows := candidate(26624, permute 3 ordered11)
theorem bill11_eq : cross11 = bill11 := by
  rw [done11]
  decide +kernel

theorem pay11 :
    charge 128 cross11 u1 q11 = 379883637350216022226333183523559172761948930733523956555581630261171856568468357262262354277028 := by
  rw [bill11_eq]
  decide +kernel

end SquareBand.Input.Plane
