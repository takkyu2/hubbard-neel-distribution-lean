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
def centre00 := quartet 32 3 11 L0p3
  (openLetters 32 true false raw0 (initial 2)) (openLetters 32 true false raw0 (toggle 0 (tip 2 false) (initial 2)))


noncomputable def stage00ff : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (toggle 0 (tip 2 false) (initial 2))) false))
theorem stage00ff_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (toggle 0 (tip 2 false) (initial 2))) false) stage00ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage00ft : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (toggle 0 (tip 2 false) (initial 2))) true))
theorem stage00ft_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (toggle 0 (tip 2 false) (initial 2))) true) stage00ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage00tf : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (toggle 0 (tip 2 false) (initial 2))) false))
theorem stage00tf_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (toggle 0 (tip 2 false) (initial 2))) false) stage00tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage00tt : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (toggle 0 (tip 2 false) (initial 2))) true))
theorem stage00tt_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (toggle 0 (tip 2 false) (initial 2))) true) stage00tt := by
  unfold singleStage
  decide +kernel

def grid00 (a b : Bool) : Rows :=
  if a then (if b then stage00tt else stage00tf)
  else (if b then stage00ft else stage00ff)

theorem assembled00 :
    centre00 = combine 32 64 11 grid00 ∧
    approved 32 3 11 L0p3 (openLetters 32 true false raw0 (initial 2)) (openLetters 32 true false raw0 (toggle 0 (tip 2 false) (initial 2))) = true := by
  unfold centre00
  rw [left0_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage00ff_ok
  · exact stage00ft_ok
  · exact stage00tf_ok
  · exact stage00tt_ok

noncomputable def plane00 : Rows := candidate(786432, combine 32 64 11 grid00)
theorem plane00_eq : centre00 = plane00 := by
  rw [assembled00.1]
  decide +kernel

theorem middle00 :
    Tape true false (leftPart table true 3) (leftHit table true false 3 (some 0))
      rho1 centre00 :=
  last_tape (a := (some 0)) tapeL0p3 tag0 (tag0.hit 0 (tip 2 false)) (by decide) (by decide) assembled00.2

def cross00 := contractRow 32 3 centre00 R0p3
theorem crossed00 :
    Accurate 3 cross00 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 3) (some 0)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle00 tapeR0p3
    (by decide) (by decide) rfl

noncomputable def piece00at0 : Rows := candidate(13312, batch plane00 right0 0 8)
theorem part00at0 : batch plane00 right0 0 8 = piece00at0 := by decide +kernel

noncomputable def piece00at8 : Rows := candidate(13312, batch plane00 right0 8 8)
theorem part00at8 : batch plane00 right0 8 8 = piece00at8 := by decide +kernel

noncomputable def piece00at16 : Rows := candidate(13312, batch plane00 right0 16 8)
theorem part00at16 : batch plane00 right0 16 8 = piece00at16 := by decide +kernel

noncomputable def piece00at24 : Rows := candidate(13312, batch plane00 right0 24 8)
theorem part00at24 : batch plane00 right0 24 8 = piece00at24 := by decide +kernel

noncomputable def piece00at32 : Rows := candidate(13312, batch plane00 right0 32 8)
theorem part00at32 : batch plane00 right0 32 8 = piece00at32 := by decide +kernel

noncomputable def piece00at40 : Rows := candidate(13312, batch plane00 right0 40 8)
theorem part00at40 : batch plane00 right0 40 8 = piece00at40 := by decide +kernel

noncomputable def piece00at48 : Rows := candidate(13312, batch plane00 right0 48 8)
theorem part00at48 : batch plane00 right0 48 8 = piece00at48 := by decide +kernel

noncomputable def piece00at56 : Rows := candidate(13312, batch plane00 right0 56 8)
theorem part00at56 : batch plane00 right0 56 8 = piece00at56 := by decide +kernel

noncomputable def piece00at64 : Rows := candidate(13312, batch plane00 right0 64 8)
theorem part00at64 : batch plane00 right0 64 8 = piece00at64 := by decide +kernel

noncomputable def piece00at72 : Rows := candidate(13312, batch plane00 right0 72 8)
theorem part00at72 : batch plane00 right0 72 8 = piece00at72 := by decide +kernel

noncomputable def piece00at80 : Rows := candidate(13312, batch plane00 right0 80 8)
theorem part00at80 : batch plane00 right0 80 8 = piece00at80 := by decide +kernel

noncomputable def piece00at88 : Rows := candidate(13312, batch plane00 right0 88 8)
theorem part00at88 : batch plane00 right0 88 8 = piece00at88 := by decide +kernel

noncomputable def piece00at96 : Rows := candidate(13312, batch plane00 right0 96 8)
theorem part00at96 : batch plane00 right0 96 8 = piece00at96 := by decide +kernel

noncomputable def piece00at104 : Rows := candidate(13312, batch plane00 right0 104 8)
theorem part00at104 : batch plane00 right0 104 8 = piece00at104 := by decide +kernel

noncomputable def piece00at112 : Rows := candidate(13312, batch plane00 right0 112 8)
theorem part00at112 : batch plane00 right0 112 8 = piece00at112 := by decide +kernel

noncomputable def piece00at120 : Rows := candidate(13312, batch plane00 right0 120 8)
theorem part00at120 : batch plane00 right0 120 8 = piece00at120 := by decide +kernel

noncomputable def piece00at128 : Rows := candidate(13312, batch plane00 right0 128 8)
theorem part00at128 : batch plane00 right0 128 8 = piece00at128 := by decide +kernel

noncomputable def piece00at136 : Rows := candidate(13312, batch plane00 right0 136 8)
theorem part00at136 : batch plane00 right0 136 8 = piece00at136 := by decide +kernel

noncomputable def piece00at144 : Rows := candidate(13312, batch plane00 right0 144 8)
theorem part00at144 : batch plane00 right0 144 8 = piece00at144 := by decide +kernel

noncomputable def piece00at152 : Rows := candidate(13312, batch plane00 right0 152 8)
theorem part00at152 : batch plane00 right0 152 8 = piece00at152 := by decide +kernel

noncomputable def piece00at160 : Rows := candidate(13312, batch plane00 right0 160 8)
theorem part00at160 : batch plane00 right0 160 8 = piece00at160 := by decide +kernel

noncomputable def piece00at168 : Rows := candidate(13312, batch plane00 right0 168 8)
theorem part00at168 : batch plane00 right0 168 8 = piece00at168 := by decide +kernel

noncomputable def piece00at176 : Rows := candidate(13312, batch plane00 right0 176 8)
theorem part00at176 : batch plane00 right0 176 8 = piece00at176 := by decide +kernel

noncomputable def piece00at184 : Rows := candidate(13312, batch plane00 right0 184 8)
theorem part00at184 : batch plane00 right0 184 8 = piece00at184 := by decide +kernel

noncomputable def piece00at192 : Rows := candidate(13312, batch plane00 right0 192 8)
theorem part00at192 : batch plane00 right0 192 8 = piece00at192 := by decide +kernel

noncomputable def piece00at200 : Rows := candidate(13312, batch plane00 right0 200 8)
theorem part00at200 : batch plane00 right0 200 8 = piece00at200 := by decide +kernel

noncomputable def piece00at208 : Rows := candidate(13312, batch plane00 right0 208 8)
theorem part00at208 : batch plane00 right0 208 8 = piece00at208 := by decide +kernel

noncomputable def piece00at216 : Rows := candidate(13312, batch plane00 right0 216 8)
theorem part00at216 : batch plane00 right0 216 8 = piece00at216 := by decide +kernel

noncomputable def piece00at224 : Rows := candidate(13312, batch plane00 right0 224 8)
theorem part00at224 : batch plane00 right0 224 8 = piece00at224 := by decide +kernel

noncomputable def piece00at232 : Rows := candidate(13312, batch plane00 right0 232 8)
theorem part00at232 : batch plane00 right0 232 8 = piece00at232 := by decide +kernel

noncomputable def piece00at240 : Rows := candidate(13312, batch plane00 right0 240 8)
theorem part00at240 : batch plane00 right0 240 8 = piece00at240 := by decide +kernel

noncomputable def piece00at248 : Rows := candidate(13312, batch plane00 right0 248 8)
theorem part00at248 : batch plane00 right0 248 8 = piece00at248 := by decide +kernel

def ordered00 : Rows := (((((piece00at0 ++ piece00at8) ++ (piece00at16 ++ piece00at24)) ++ ((piece00at32 ++ piece00at40) ++ (piece00at48 ++ piece00at56))) ++ (((piece00at64 ++ piece00at72) ++ (piece00at80 ++ piece00at88)) ++ ((piece00at96 ++ piece00at104) ++ (piece00at112 ++ piece00at120)))) ++ ((((piece00at128 ++ piece00at136) ++ (piece00at144 ++ piece00at152)) ++ ((piece00at160 ++ piece00at168) ++ (piece00at176 ++ piece00at184))) ++ (((piece00at192 ++ piece00at200) ++ (piece00at208 ++ piece00at216)) ++ ((piece00at224 ++ piece00at232) ++ (piece00at240 ++ piece00at248)))))

theorem done00 : cross00 = permute 3 ordered00 := by
  unfold cross00
  rw [plane00_eq]
  exact contract_batches right0_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part00at0
    part00at8)
    (@batch_join _ _ _ _ 16 8 8
    part00at16
    part00at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part00at32
    part00at40)
    (@batch_join _ _ _ _ 48 8 8
    part00at48
    part00at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part00at64
    part00at72)
    (@batch_join _ _ _ _ 80 8 8
    part00at80
    part00at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part00at96
    part00at104)
    (@batch_join _ _ _ _ 112 8 8
    part00at112
    part00at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part00at128
    part00at136)
    (@batch_join _ _ _ _ 144 8 8
    part00at144
    part00at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part00at160
    part00at168)
    (@batch_join _ _ _ _ 176 8 8
    part00at176
    part00at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part00at192
    part00at200)
    (@batch_join _ _ _ _ 208 8 8
    part00at208
    part00at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part00at224
    part00at232)
    (@batch_join _ _ _ _ 240 8 8
    part00at240
    part00at248)))))

noncomputable def bill00 : Rows := candidate(26624, permute 3 ordered00)
theorem bill00_eq : cross00 = bill00 := by
  rw [done00]
  decide +kernel

theorem pay00 :
    charge 128 cross00 u0 q00 = 668423555062012402220088854555118592023062927621690799104166632666486834955903990985907656726252 := by
  rw [bill00_eq]
  decide +kernel

end SquareBand.Input.Plane
