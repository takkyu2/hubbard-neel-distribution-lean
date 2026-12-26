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
def centre02 := quartet 32 3 11 L0p3
  (openLetters 32 true false raw0 (initial 2)) (openLetters 32 true false raw0 (toggle 2 (tip 2 false) (initial 2)))


noncomputable def stage02ff : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (toggle 2 (tip 2 false) (initial 2))) false))
theorem stage02ff_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (toggle 2 (tip 2 false) (initial 2))) false) stage02ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage02ft : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (toggle 2 (tip 2 false) (initial 2))) true))
theorem stage02ft_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (toggle 2 (tip 2 false) (initial 2))) true) stage02ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage02tf : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (toggle 2 (tip 2 false) (initial 2))) false))
theorem stage02tf_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (toggle 2 (tip 2 false) (initial 2))) false) stage02tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage02tt : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (toggle 2 (tip 2 false) (initial 2))) true))
theorem stage02tt_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (toggle 2 (tip 2 false) (initial 2))) true) stage02tt := by
  unfold singleStage
  decide +kernel

def grid02 (a b : Bool) : Rows :=
  if a then (if b then stage02tt else stage02tf)
  else (if b then stage02ft else stage02ff)

theorem assembled02 :
    centre02 = combine 32 64 11 grid02 ∧
    approved 32 3 11 L0p3 (openLetters 32 true false raw0 (initial 2)) (openLetters 32 true false raw0 (toggle 2 (tip 2 false) (initial 2))) = true := by
  unfold centre02
  rw [left0_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage02ff_ok
  · exact stage02ft_ok
  · exact stage02tf_ok
  · exact stage02tt_ok

noncomputable def plane02 : Rows := candidate(786432, combine 32 64 11 grid02)
theorem plane02_eq : centre02 = plane02 := by
  rw [assembled02.1]
  decide +kernel

theorem middle02 :
    Tape true false (leftPart table true 3) (leftHit table true false 3 (some 2))
      rho1 centre02 :=
  last_tape (a := (some 2)) tapeL0p3 tag0 (tag0.hit 2 (tip 2 false)) (by decide) (by decide) assembled02.2

def cross02 := contractRow 32 3 centre02 R0p3
theorem crossed02 :
    Accurate 3 cross02 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 3) (some 2)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle02 tapeR0p3
    (by decide) (by decide) rfl

noncomputable def piece02at0 : Rows := candidate(13312, batch plane02 right0 0 8)
theorem part02at0 : batch plane02 right0 0 8 = piece02at0 := by decide +kernel

noncomputable def piece02at8 : Rows := candidate(13312, batch plane02 right0 8 8)
theorem part02at8 : batch plane02 right0 8 8 = piece02at8 := by decide +kernel

noncomputable def piece02at16 : Rows := candidate(13312, batch plane02 right0 16 8)
theorem part02at16 : batch plane02 right0 16 8 = piece02at16 := by decide +kernel

noncomputable def piece02at24 : Rows := candidate(13312, batch plane02 right0 24 8)
theorem part02at24 : batch plane02 right0 24 8 = piece02at24 := by decide +kernel

noncomputable def piece02at32 : Rows := candidate(13312, batch plane02 right0 32 8)
theorem part02at32 : batch plane02 right0 32 8 = piece02at32 := by decide +kernel

noncomputable def piece02at40 : Rows := candidate(13312, batch plane02 right0 40 8)
theorem part02at40 : batch plane02 right0 40 8 = piece02at40 := by decide +kernel

noncomputable def piece02at48 : Rows := candidate(13312, batch plane02 right0 48 8)
theorem part02at48 : batch plane02 right0 48 8 = piece02at48 := by decide +kernel

noncomputable def piece02at56 : Rows := candidate(13312, batch plane02 right0 56 8)
theorem part02at56 : batch plane02 right0 56 8 = piece02at56 := by decide +kernel

noncomputable def piece02at64 : Rows := candidate(13312, batch plane02 right0 64 8)
theorem part02at64 : batch plane02 right0 64 8 = piece02at64 := by decide +kernel

noncomputable def piece02at72 : Rows := candidate(13312, batch plane02 right0 72 8)
theorem part02at72 : batch plane02 right0 72 8 = piece02at72 := by decide +kernel

noncomputable def piece02at80 : Rows := candidate(13312, batch plane02 right0 80 8)
theorem part02at80 : batch plane02 right0 80 8 = piece02at80 := by decide +kernel

noncomputable def piece02at88 : Rows := candidate(13312, batch plane02 right0 88 8)
theorem part02at88 : batch plane02 right0 88 8 = piece02at88 := by decide +kernel

noncomputable def piece02at96 : Rows := candidate(13312, batch plane02 right0 96 8)
theorem part02at96 : batch plane02 right0 96 8 = piece02at96 := by decide +kernel

noncomputable def piece02at104 : Rows := candidate(13312, batch plane02 right0 104 8)
theorem part02at104 : batch plane02 right0 104 8 = piece02at104 := by decide +kernel

noncomputable def piece02at112 : Rows := candidate(13312, batch plane02 right0 112 8)
theorem part02at112 : batch plane02 right0 112 8 = piece02at112 := by decide +kernel

noncomputable def piece02at120 : Rows := candidate(13312, batch plane02 right0 120 8)
theorem part02at120 : batch plane02 right0 120 8 = piece02at120 := by decide +kernel

noncomputable def piece02at128 : Rows := candidate(13312, batch plane02 right0 128 8)
theorem part02at128 : batch plane02 right0 128 8 = piece02at128 := by decide +kernel

noncomputable def piece02at136 : Rows := candidate(13312, batch plane02 right0 136 8)
theorem part02at136 : batch plane02 right0 136 8 = piece02at136 := by decide +kernel

noncomputable def piece02at144 : Rows := candidate(13312, batch plane02 right0 144 8)
theorem part02at144 : batch plane02 right0 144 8 = piece02at144 := by decide +kernel

noncomputable def piece02at152 : Rows := candidate(13312, batch plane02 right0 152 8)
theorem part02at152 : batch plane02 right0 152 8 = piece02at152 := by decide +kernel

noncomputable def piece02at160 : Rows := candidate(13312, batch plane02 right0 160 8)
theorem part02at160 : batch plane02 right0 160 8 = piece02at160 := by decide +kernel

noncomputable def piece02at168 : Rows := candidate(13312, batch plane02 right0 168 8)
theorem part02at168 : batch plane02 right0 168 8 = piece02at168 := by decide +kernel

noncomputable def piece02at176 : Rows := candidate(13312, batch plane02 right0 176 8)
theorem part02at176 : batch plane02 right0 176 8 = piece02at176 := by decide +kernel

noncomputable def piece02at184 : Rows := candidate(13312, batch plane02 right0 184 8)
theorem part02at184 : batch plane02 right0 184 8 = piece02at184 := by decide +kernel

noncomputable def piece02at192 : Rows := candidate(13312, batch plane02 right0 192 8)
theorem part02at192 : batch plane02 right0 192 8 = piece02at192 := by decide +kernel

noncomputable def piece02at200 : Rows := candidate(13312, batch plane02 right0 200 8)
theorem part02at200 : batch plane02 right0 200 8 = piece02at200 := by decide +kernel

noncomputable def piece02at208 : Rows := candidate(13312, batch plane02 right0 208 8)
theorem part02at208 : batch plane02 right0 208 8 = piece02at208 := by decide +kernel

noncomputable def piece02at216 : Rows := candidate(13312, batch plane02 right0 216 8)
theorem part02at216 : batch plane02 right0 216 8 = piece02at216 := by decide +kernel

noncomputable def piece02at224 : Rows := candidate(13312, batch plane02 right0 224 8)
theorem part02at224 : batch plane02 right0 224 8 = piece02at224 := by decide +kernel

noncomputable def piece02at232 : Rows := candidate(13312, batch plane02 right0 232 8)
theorem part02at232 : batch plane02 right0 232 8 = piece02at232 := by decide +kernel

noncomputable def piece02at240 : Rows := candidate(13312, batch plane02 right0 240 8)
theorem part02at240 : batch plane02 right0 240 8 = piece02at240 := by decide +kernel

noncomputable def piece02at248 : Rows := candidate(13312, batch plane02 right0 248 8)
theorem part02at248 : batch plane02 right0 248 8 = piece02at248 := by decide +kernel

def ordered02 : Rows := (((((piece02at0 ++ piece02at8) ++ (piece02at16 ++ piece02at24)) ++ ((piece02at32 ++ piece02at40) ++ (piece02at48 ++ piece02at56))) ++ (((piece02at64 ++ piece02at72) ++ (piece02at80 ++ piece02at88)) ++ ((piece02at96 ++ piece02at104) ++ (piece02at112 ++ piece02at120)))) ++ ((((piece02at128 ++ piece02at136) ++ (piece02at144 ++ piece02at152)) ++ ((piece02at160 ++ piece02at168) ++ (piece02at176 ++ piece02at184))) ++ (((piece02at192 ++ piece02at200) ++ (piece02at208 ++ piece02at216)) ++ ((piece02at224 ++ piece02at232) ++ (piece02at240 ++ piece02at248)))))

theorem done02 : cross02 = permute 3 ordered02 := by
  unfold cross02
  rw [plane02_eq]
  exact contract_batches right0_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part02at0
    part02at8)
    (@batch_join _ _ _ _ 16 8 8
    part02at16
    part02at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part02at32
    part02at40)
    (@batch_join _ _ _ _ 48 8 8
    part02at48
    part02at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part02at64
    part02at72)
    (@batch_join _ _ _ _ 80 8 8
    part02at80
    part02at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part02at96
    part02at104)
    (@batch_join _ _ _ _ 112 8 8
    part02at112
    part02at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part02at128
    part02at136)
    (@batch_join _ _ _ _ 144 8 8
    part02at144
    part02at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part02at160
    part02at168)
    (@batch_join _ _ _ _ 176 8 8
    part02at176
    part02at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part02at192
    part02at200)
    (@batch_join _ _ _ _ 208 8 8
    part02at208
    part02at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part02at224
    part02at232)
    (@batch_join _ _ _ _ 240 8 8
    part02at240
    part02at248)))))

noncomputable def bill02 : Rows := candidate(26624, permute 3 ordered02)
theorem bill02_eq : cross02 = bill02 := by
  rw [done02]
  decide +kernel

theorem pay02 :
    charge 128 cross02 u0 q02 = 379470076677789348822436896994527426513522351970649994173491377705262646016930778942029679470576 := by
  rw [bill02_eq]
  decide +kernel

end SquareBand.Input.Plane
