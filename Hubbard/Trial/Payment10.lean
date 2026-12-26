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
def centre10 := quartet 32 3 11 L1p3
  (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (toggle 0 (tip 2 true) (initial 2)))


noncomputable def stage10ff : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (toggle 0 (tip 2 true) (initial 2))) false))
theorem stage10ff_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (toggle 0 (tip 2 true) (initial 2))) false) stage10ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage10ft : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (toggle 0 (tip 2 true) (initial 2))) true))
theorem stage10ft_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (toggle 0 (tip 2 true) (initial 2))) true) stage10ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage10tf : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (toggle 0 (tip 2 true) (initial 2))) false))
theorem stage10tf_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (toggle 0 (tip 2 true) (initial 2))) false) stage10tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage10tt : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (toggle 0 (tip 2 true) (initial 2))) true))
theorem stage10tt_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (toggle 0 (tip 2 true) (initial 2))) true) stage10tt := by
  unfold singleStage
  decide +kernel

def grid10 (a b : Bool) : Rows :=
  if a then (if b then stage10tt else stage10tf)
  else (if b then stage10ft else stage10ff)

theorem assembled10 :
    centre10 = combine 32 64 11 grid10 ∧
    approved 32 3 11 L1p3 (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (toggle 0 (tip 2 true) (initial 2))) = true := by
  unfold centre10
  rw [left1_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage10ff_ok
  · exact stage10ft_ok
  · exact stage10tf_ok
  · exact stage10tt_ok

noncomputable def plane10 : Rows := candidate(786432, combine 32 64 11 grid10)
theorem plane10_eq : centre10 = plane10 := by
  rw [assembled10.1]
  decide +kernel

theorem middle10 :
    Tape true true (leftPart table true 3) (leftHit table true true 3 (some 0))
      rho1 centre10 :=
  last_tape (a := (some 0)) tapeL1p3 tag0 (tag0.hit 0 (tip 2 true)) (by decide) (by decide) assembled10.2

def cross10 := contractRow 32 3 centre10 R1p3
theorem crossed10 :
    Accurate 3 cross10 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 3) (some 0)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle10 tapeR1p3
    (by decide) (by decide) rfl

noncomputable def piece10at0 : Rows := candidate(13312, batch plane10 right1 0 8)
theorem part10at0 : batch plane10 right1 0 8 = piece10at0 := by decide +kernel

noncomputable def piece10at8 : Rows := candidate(13312, batch plane10 right1 8 8)
theorem part10at8 : batch plane10 right1 8 8 = piece10at8 := by decide +kernel

noncomputable def piece10at16 : Rows := candidate(13312, batch plane10 right1 16 8)
theorem part10at16 : batch plane10 right1 16 8 = piece10at16 := by decide +kernel

noncomputable def piece10at24 : Rows := candidate(13312, batch plane10 right1 24 8)
theorem part10at24 : batch plane10 right1 24 8 = piece10at24 := by decide +kernel

noncomputable def piece10at32 : Rows := candidate(13312, batch plane10 right1 32 8)
theorem part10at32 : batch plane10 right1 32 8 = piece10at32 := by decide +kernel

noncomputable def piece10at40 : Rows := candidate(13312, batch plane10 right1 40 8)
theorem part10at40 : batch plane10 right1 40 8 = piece10at40 := by decide +kernel

noncomputable def piece10at48 : Rows := candidate(13312, batch plane10 right1 48 8)
theorem part10at48 : batch plane10 right1 48 8 = piece10at48 := by decide +kernel

noncomputable def piece10at56 : Rows := candidate(13312, batch plane10 right1 56 8)
theorem part10at56 : batch plane10 right1 56 8 = piece10at56 := by decide +kernel

noncomputable def piece10at64 : Rows := candidate(13312, batch plane10 right1 64 8)
theorem part10at64 : batch plane10 right1 64 8 = piece10at64 := by decide +kernel

noncomputable def piece10at72 : Rows := candidate(13312, batch plane10 right1 72 8)
theorem part10at72 : batch plane10 right1 72 8 = piece10at72 := by decide +kernel

noncomputable def piece10at80 : Rows := candidate(13312, batch plane10 right1 80 8)
theorem part10at80 : batch plane10 right1 80 8 = piece10at80 := by decide +kernel

noncomputable def piece10at88 : Rows := candidate(13312, batch plane10 right1 88 8)
theorem part10at88 : batch plane10 right1 88 8 = piece10at88 := by decide +kernel

noncomputable def piece10at96 : Rows := candidate(13312, batch plane10 right1 96 8)
theorem part10at96 : batch plane10 right1 96 8 = piece10at96 := by decide +kernel

noncomputable def piece10at104 : Rows := candidate(13312, batch plane10 right1 104 8)
theorem part10at104 : batch plane10 right1 104 8 = piece10at104 := by decide +kernel

noncomputable def piece10at112 : Rows := candidate(13312, batch plane10 right1 112 8)
theorem part10at112 : batch plane10 right1 112 8 = piece10at112 := by decide +kernel

noncomputable def piece10at120 : Rows := candidate(13312, batch plane10 right1 120 8)
theorem part10at120 : batch plane10 right1 120 8 = piece10at120 := by decide +kernel

noncomputable def piece10at128 : Rows := candidate(13312, batch plane10 right1 128 8)
theorem part10at128 : batch plane10 right1 128 8 = piece10at128 := by decide +kernel

noncomputable def piece10at136 : Rows := candidate(13312, batch plane10 right1 136 8)
theorem part10at136 : batch plane10 right1 136 8 = piece10at136 := by decide +kernel

noncomputable def piece10at144 : Rows := candidate(13312, batch plane10 right1 144 8)
theorem part10at144 : batch plane10 right1 144 8 = piece10at144 := by decide +kernel

noncomputable def piece10at152 : Rows := candidate(13312, batch plane10 right1 152 8)
theorem part10at152 : batch plane10 right1 152 8 = piece10at152 := by decide +kernel

noncomputable def piece10at160 : Rows := candidate(13312, batch plane10 right1 160 8)
theorem part10at160 : batch plane10 right1 160 8 = piece10at160 := by decide +kernel

noncomputable def piece10at168 : Rows := candidate(13312, batch plane10 right1 168 8)
theorem part10at168 : batch plane10 right1 168 8 = piece10at168 := by decide +kernel

noncomputable def piece10at176 : Rows := candidate(13312, batch plane10 right1 176 8)
theorem part10at176 : batch plane10 right1 176 8 = piece10at176 := by decide +kernel

noncomputable def piece10at184 : Rows := candidate(13312, batch plane10 right1 184 8)
theorem part10at184 : batch plane10 right1 184 8 = piece10at184 := by decide +kernel

noncomputable def piece10at192 : Rows := candidate(13312, batch plane10 right1 192 8)
theorem part10at192 : batch plane10 right1 192 8 = piece10at192 := by decide +kernel

noncomputable def piece10at200 : Rows := candidate(13312, batch plane10 right1 200 8)
theorem part10at200 : batch plane10 right1 200 8 = piece10at200 := by decide +kernel

noncomputable def piece10at208 : Rows := candidate(13312, batch plane10 right1 208 8)
theorem part10at208 : batch plane10 right1 208 8 = piece10at208 := by decide +kernel

noncomputable def piece10at216 : Rows := candidate(13312, batch plane10 right1 216 8)
theorem part10at216 : batch plane10 right1 216 8 = piece10at216 := by decide +kernel

noncomputable def piece10at224 : Rows := candidate(13312, batch plane10 right1 224 8)
theorem part10at224 : batch plane10 right1 224 8 = piece10at224 := by decide +kernel

noncomputable def piece10at232 : Rows := candidate(13312, batch plane10 right1 232 8)
theorem part10at232 : batch plane10 right1 232 8 = piece10at232 := by decide +kernel

noncomputable def piece10at240 : Rows := candidate(13312, batch plane10 right1 240 8)
theorem part10at240 : batch plane10 right1 240 8 = piece10at240 := by decide +kernel

noncomputable def piece10at248 : Rows := candidate(13312, batch plane10 right1 248 8)
theorem part10at248 : batch plane10 right1 248 8 = piece10at248 := by decide +kernel

def ordered10 : Rows := (((((piece10at0 ++ piece10at8) ++ (piece10at16 ++ piece10at24)) ++ ((piece10at32 ++ piece10at40) ++ (piece10at48 ++ piece10at56))) ++ (((piece10at64 ++ piece10at72) ++ (piece10at80 ++ piece10at88)) ++ ((piece10at96 ++ piece10at104) ++ (piece10at112 ++ piece10at120)))) ++ ((((piece10at128 ++ piece10at136) ++ (piece10at144 ++ piece10at152)) ++ ((piece10at160 ++ piece10at168) ++ (piece10at176 ++ piece10at184))) ++ (((piece10at192 ++ piece10at200) ++ (piece10at208 ++ piece10at216)) ++ ((piece10at224 ++ piece10at232) ++ (piece10at240 ++ piece10at248)))))

theorem done10 : cross10 = permute 3 ordered10 := by
  unfold cross10
  rw [plane10_eq]
  exact contract_batches right1_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part10at0
    part10at8)
    (@batch_join _ _ _ _ 16 8 8
    part10at16
    part10at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part10at32
    part10at40)
    (@batch_join _ _ _ _ 48 8 8
    part10at48
    part10at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part10at64
    part10at72)
    (@batch_join _ _ _ _ 80 8 8
    part10at80
    part10at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part10at96
    part10at104)
    (@batch_join _ _ _ _ 112 8 8
    part10at112
    part10at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part10at128
    part10at136)
    (@batch_join _ _ _ _ 144 8 8
    part10at144
    part10at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part10at160
    part10at168)
    (@batch_join _ _ _ _ 176 8 8
    part10at176
    part10at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part10at192
    part10at200)
    (@batch_join _ _ _ _ 208 8 8
    part10at208
    part10at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part10at224
    part10at232)
    (@batch_join _ _ _ _ 240 8 8
    part10at240
    part10at248)))))

noncomputable def bill10 : Rows := candidate(26624, permute 3 ordered10)
theorem bill10_eq : cross10 = bill10 := by
  rw [done10]
  decide +kernel

theorem pay10 :
    charge 128 cross10 u1 q10 = 668497684562166879303592323853879486879763246667742870063558265842149614637468525620784089796186 := by
  rw [bill10_eq]
  decide +kernel

end SquareBand.Input.Plane
