module

meta import Hubbard.NumWitness
public import Hubbard.Trial.Wing0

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
def centre01 := quartet 32 3 11 L0p3
  (openLetters 32 true false raw0 (initial 2)) (openLetters 32 true false raw0 (toggle 1 (tip 2 false) (initial 2)))


noncomputable def stage01ff : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (toggle 1 (tip 2 false) (initial 2))) false))
theorem stage01ff_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (toggle 1 (tip 2 false) (initial 2))) false) stage01ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage01ft : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (toggle 1 (tip 2 false) (initial 2))) true))
theorem stage01ft_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (toggle 1 (tip 2 false) (initial 2))) true) stage01ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage01tf : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (toggle 1 (tip 2 false) (initial 2))) false))
theorem stage01tf_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (toggle 1 (tip 2 false) (initial 2))) false) stage01tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage01tt : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (toggle 1 (tip 2 false) (initial 2))) true))
theorem stage01tt_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (toggle 1 (tip 2 false) (initial 2))) true) stage01tt := by
  unfold singleStage
  decide +kernel

def grid01 (a b : Bool) : Rows :=
  if a then (if b then stage01tt else stage01tf)
  else (if b then stage01ft else stage01ff)

theorem assembled01 :
    centre01 = combine 32 64 11 grid01 ∧
    approved 32 3 11 L0p3 (openLetters 32 true false raw0 (initial 2)) (openLetters 32 true false raw0 (toggle 1 (tip 2 false) (initial 2))) = true := by
  unfold centre01
  rw [left0_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage01ff_ok
  · exact stage01ft_ok
  · exact stage01tf_ok
  · exact stage01tt_ok

noncomputable def plane01 : Rows := candidate(786432, combine 32 64 11 grid01)
theorem plane01_eq : centre01 = plane01 := by
  rw [assembled01.1]
  decide +kernel

theorem middle01 :
    Tape true false (leftPart table true 3) (leftHit table true false 3 (some 1))
      rho1 centre01 :=
  last_tape (a := (some 1)) tapeL0p3 tag0 (tag0.hit 1 (tip 2 false)) (by decide) (by decide) assembled01.2

def cross01 := contractRow 32 3 centre01 R0p3
theorem crossed01 :
    Accurate 3 cross01 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 3) (some 1)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle01 tapeR0p3
    (by decide) (by decide) rfl

noncomputable def piece01at0 : Rows := candidate(13312, batch plane01 right0 0 8)
theorem part01at0 : batch plane01 right0 0 8 = piece01at0 := by decide +kernel

noncomputable def piece01at8 : Rows := candidate(13312, batch plane01 right0 8 8)
theorem part01at8 : batch plane01 right0 8 8 = piece01at8 := by decide +kernel

noncomputable def piece01at16 : Rows := candidate(13312, batch plane01 right0 16 8)
theorem part01at16 : batch plane01 right0 16 8 = piece01at16 := by decide +kernel

noncomputable def piece01at24 : Rows := candidate(13312, batch plane01 right0 24 8)
theorem part01at24 : batch plane01 right0 24 8 = piece01at24 := by decide +kernel

noncomputable def piece01at32 : Rows := candidate(13312, batch plane01 right0 32 8)
theorem part01at32 : batch plane01 right0 32 8 = piece01at32 := by decide +kernel

noncomputable def piece01at40 : Rows := candidate(13312, batch plane01 right0 40 8)
theorem part01at40 : batch plane01 right0 40 8 = piece01at40 := by decide +kernel

noncomputable def piece01at48 : Rows := candidate(13312, batch plane01 right0 48 8)
theorem part01at48 : batch plane01 right0 48 8 = piece01at48 := by decide +kernel

noncomputable def piece01at56 : Rows := candidate(13312, batch plane01 right0 56 8)
theorem part01at56 : batch plane01 right0 56 8 = piece01at56 := by decide +kernel

noncomputable def piece01at64 : Rows := candidate(13312, batch plane01 right0 64 8)
theorem part01at64 : batch plane01 right0 64 8 = piece01at64 := by decide +kernel

noncomputable def piece01at72 : Rows := candidate(13312, batch plane01 right0 72 8)
theorem part01at72 : batch plane01 right0 72 8 = piece01at72 := by decide +kernel

noncomputable def piece01at80 : Rows := candidate(13312, batch plane01 right0 80 8)
theorem part01at80 : batch plane01 right0 80 8 = piece01at80 := by decide +kernel

noncomputable def piece01at88 : Rows := candidate(13312, batch plane01 right0 88 8)
theorem part01at88 : batch plane01 right0 88 8 = piece01at88 := by decide +kernel

noncomputable def piece01at96 : Rows := candidate(13312, batch plane01 right0 96 8)
theorem part01at96 : batch plane01 right0 96 8 = piece01at96 := by decide +kernel

noncomputable def piece01at104 : Rows := candidate(13312, batch plane01 right0 104 8)
theorem part01at104 : batch plane01 right0 104 8 = piece01at104 := by decide +kernel

noncomputable def piece01at112 : Rows := candidate(13312, batch plane01 right0 112 8)
theorem part01at112 : batch plane01 right0 112 8 = piece01at112 := by decide +kernel

noncomputable def piece01at120 : Rows := candidate(13312, batch plane01 right0 120 8)
theorem part01at120 : batch plane01 right0 120 8 = piece01at120 := by decide +kernel

noncomputable def piece01at128 : Rows := candidate(13312, batch plane01 right0 128 8)
theorem part01at128 : batch plane01 right0 128 8 = piece01at128 := by decide +kernel

noncomputable def piece01at136 : Rows := candidate(13312, batch plane01 right0 136 8)
theorem part01at136 : batch plane01 right0 136 8 = piece01at136 := by decide +kernel

noncomputable def piece01at144 : Rows := candidate(13312, batch plane01 right0 144 8)
theorem part01at144 : batch plane01 right0 144 8 = piece01at144 := by decide +kernel

noncomputable def piece01at152 : Rows := candidate(13312, batch plane01 right0 152 8)
theorem part01at152 : batch plane01 right0 152 8 = piece01at152 := by decide +kernel

noncomputable def piece01at160 : Rows := candidate(13312, batch plane01 right0 160 8)
theorem part01at160 : batch plane01 right0 160 8 = piece01at160 := by decide +kernel

noncomputable def piece01at168 : Rows := candidate(13312, batch plane01 right0 168 8)
theorem part01at168 : batch plane01 right0 168 8 = piece01at168 := by decide +kernel

noncomputable def piece01at176 : Rows := candidate(13312, batch plane01 right0 176 8)
theorem part01at176 : batch plane01 right0 176 8 = piece01at176 := by decide +kernel

noncomputable def piece01at184 : Rows := candidate(13312, batch plane01 right0 184 8)
theorem part01at184 : batch plane01 right0 184 8 = piece01at184 := by decide +kernel

noncomputable def piece01at192 : Rows := candidate(13312, batch plane01 right0 192 8)
theorem part01at192 : batch plane01 right0 192 8 = piece01at192 := by decide +kernel

noncomputable def piece01at200 : Rows := candidate(13312, batch plane01 right0 200 8)
theorem part01at200 : batch plane01 right0 200 8 = piece01at200 := by decide +kernel

noncomputable def piece01at208 : Rows := candidate(13312, batch plane01 right0 208 8)
theorem part01at208 : batch plane01 right0 208 8 = piece01at208 := by decide +kernel

noncomputable def piece01at216 : Rows := candidate(13312, batch plane01 right0 216 8)
theorem part01at216 : batch plane01 right0 216 8 = piece01at216 := by decide +kernel

noncomputable def piece01at224 : Rows := candidate(13312, batch plane01 right0 224 8)
theorem part01at224 : batch plane01 right0 224 8 = piece01at224 := by decide +kernel

noncomputable def piece01at232 : Rows := candidate(13312, batch plane01 right0 232 8)
theorem part01at232 : batch plane01 right0 232 8 = piece01at232 := by decide +kernel

noncomputable def piece01at240 : Rows := candidate(13312, batch plane01 right0 240 8)
theorem part01at240 : batch plane01 right0 240 8 = piece01at240 := by decide +kernel

noncomputable def piece01at248 : Rows := candidate(13312, batch plane01 right0 248 8)
theorem part01at248 : batch plane01 right0 248 8 = piece01at248 := by decide +kernel

def ordered01 : Rows := (((((piece01at0 ++ piece01at8) ++ (piece01at16 ++ piece01at24)) ++ ((piece01at32 ++ piece01at40) ++ (piece01at48 ++ piece01at56))) ++ (((piece01at64 ++ piece01at72) ++ (piece01at80 ++ piece01at88)) ++ ((piece01at96 ++ piece01at104) ++ (piece01at112 ++ piece01at120)))) ++ ((((piece01at128 ++ piece01at136) ++ (piece01at144 ++ piece01at152)) ++ ((piece01at160 ++ piece01at168) ++ (piece01at176 ++ piece01at184))) ++ (((piece01at192 ++ piece01at200) ++ (piece01at208 ++ piece01at216)) ++ ((piece01at224 ++ piece01at232) ++ (piece01at240 ++ piece01at248)))))

theorem done01 : cross01 = permute 3 ordered01 := by
  unfold cross01
  rw [plane01_eq]
  exact contract_batches right0_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part01at0
    part01at8)
    (@batch_join _ _ _ _ 16 8 8
    part01at16
    part01at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part01at32
    part01at40)
    (@batch_join _ _ _ _ 48 8 8
    part01at48
    part01at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part01at64
    part01at72)
    (@batch_join _ _ _ _ 80 8 8
    part01at80
    part01at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part01at96
    part01at104)
    (@batch_join _ _ _ _ 112 8 8
    part01at112
    part01at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part01at128
    part01at136)
    (@batch_join _ _ _ _ 144 8 8
    part01at144
    part01at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part01at160
    part01at168)
    (@batch_join _ _ _ _ 176 8 8
    part01at176
    part01at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part01at192
    part01at200)
    (@batch_join _ _ _ _ 208 8 8
    part01at208
    part01at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part01at224
    part01at232)
    (@batch_join _ _ _ _ 240 8 8
    part01at240
    part01at248)))))

noncomputable def bill01 : Rows := candidate(26624, permute 3 ordered01)
theorem bill01_eq : cross01 = bill01 := by
  rw [done01]
  decide +kernel

theorem pay01 :
    charge 128 cross01 u0 q01 = 379561888443791184297744302968145393972133990440589275350137140029880929299415641777232611692808 := by
  rw [bill01_eq]
  decide +kernel

end SquareBand.Input.Plane
