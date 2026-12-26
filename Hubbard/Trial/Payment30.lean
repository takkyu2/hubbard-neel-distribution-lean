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
def centre30 := quartet 32 3 11 L3p3
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (toggle 0 (tip 2 true) (initial 2)))


noncomputable def stage30ff : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (toggle 0 (tip 2 true) (initial 2))) false))
theorem stage30ff_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (toggle 0 (tip 2 true) (initial 2))) false) stage30ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage30ft : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (toggle 0 (tip 2 true) (initial 2))) true))
theorem stage30ft_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (toggle 0 (tip 2 true) (initial 2))) true) stage30ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage30tf : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (toggle 0 (tip 2 true) (initial 2))) false))
theorem stage30tf_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (toggle 0 (tip 2 true) (initial 2))) false) stage30tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage30tt : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (toggle 0 (tip 2 true) (initial 2))) true))
theorem stage30tt_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (toggle 0 (tip 2 true) (initial 2))) true) stage30tt := by
  unfold singleStage
  decide +kernel

def grid30 (a b : Bool) : Rows :=
  if a then (if b then stage30tt else stage30tf)
  else (if b then stage30ft else stage30ff)

theorem assembled30 :
    centre30 = combine 32 64 11 grid30 ∧
    approved 32 3 11 L3p3 (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (toggle 0 (tip 2 true) (initial 2))) = true := by
  unfold centre30
  rw [left3_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage30ff_ok
  · exact stage30ft_ok
  · exact stage30tf_ok
  · exact stage30tt_ok

noncomputable def plane30 : Rows := candidate(786432, combine 32 64 11 grid30)
theorem plane30_eq : centre30 = plane30 := by
  rw [assembled30.1]
  decide +kernel

theorem middle30 :
    Tape true true (leftPart table false 3) (leftHit table false true 3 (some 0))
      rho0 centre30 :=
  last_tape (a := (some 0)) tapeL3p3 tag1 (tag1.hit 0 (tip 2 true)) (by decide) (by decide) assembled30.2

def cross30 := contractRow 32 3 centre30 R3p3
theorem crossed30 :
    Accurate 3 cross30 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 3) (some 0)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle30 tapeR3p3
    (by decide) (by decide) rfl

noncomputable def piece30at0 : Rows := candidate(13312, batch plane30 right3 0 8)
theorem part30at0 : batch plane30 right3 0 8 = piece30at0 := by decide +kernel

noncomputable def piece30at8 : Rows := candidate(13312, batch plane30 right3 8 8)
theorem part30at8 : batch plane30 right3 8 8 = piece30at8 := by decide +kernel

noncomputable def piece30at16 : Rows := candidate(13312, batch plane30 right3 16 8)
theorem part30at16 : batch plane30 right3 16 8 = piece30at16 := by decide +kernel

noncomputable def piece30at24 : Rows := candidate(13312, batch plane30 right3 24 8)
theorem part30at24 : batch plane30 right3 24 8 = piece30at24 := by decide +kernel

noncomputable def piece30at32 : Rows := candidate(13312, batch plane30 right3 32 8)
theorem part30at32 : batch plane30 right3 32 8 = piece30at32 := by decide +kernel

noncomputable def piece30at40 : Rows := candidate(13312, batch plane30 right3 40 8)
theorem part30at40 : batch plane30 right3 40 8 = piece30at40 := by decide +kernel

noncomputable def piece30at48 : Rows := candidate(13312, batch plane30 right3 48 8)
theorem part30at48 : batch plane30 right3 48 8 = piece30at48 := by decide +kernel

noncomputable def piece30at56 : Rows := candidate(13312, batch plane30 right3 56 8)
theorem part30at56 : batch plane30 right3 56 8 = piece30at56 := by decide +kernel

noncomputable def piece30at64 : Rows := candidate(13312, batch plane30 right3 64 8)
theorem part30at64 : batch plane30 right3 64 8 = piece30at64 := by decide +kernel

noncomputable def piece30at72 : Rows := candidate(13312, batch plane30 right3 72 8)
theorem part30at72 : batch plane30 right3 72 8 = piece30at72 := by decide +kernel

noncomputable def piece30at80 : Rows := candidate(13312, batch plane30 right3 80 8)
theorem part30at80 : batch plane30 right3 80 8 = piece30at80 := by decide +kernel

noncomputable def piece30at88 : Rows := candidate(13312, batch plane30 right3 88 8)
theorem part30at88 : batch plane30 right3 88 8 = piece30at88 := by decide +kernel

noncomputable def piece30at96 : Rows := candidate(13312, batch plane30 right3 96 8)
theorem part30at96 : batch plane30 right3 96 8 = piece30at96 := by decide +kernel

noncomputable def piece30at104 : Rows := candidate(13312, batch plane30 right3 104 8)
theorem part30at104 : batch plane30 right3 104 8 = piece30at104 := by decide +kernel

noncomputable def piece30at112 : Rows := candidate(13312, batch plane30 right3 112 8)
theorem part30at112 : batch plane30 right3 112 8 = piece30at112 := by decide +kernel

noncomputable def piece30at120 : Rows := candidate(13312, batch plane30 right3 120 8)
theorem part30at120 : batch plane30 right3 120 8 = piece30at120 := by decide +kernel

noncomputable def piece30at128 : Rows := candidate(13312, batch plane30 right3 128 8)
theorem part30at128 : batch plane30 right3 128 8 = piece30at128 := by decide +kernel

noncomputable def piece30at136 : Rows := candidate(13312, batch plane30 right3 136 8)
theorem part30at136 : batch plane30 right3 136 8 = piece30at136 := by decide +kernel

noncomputable def piece30at144 : Rows := candidate(13312, batch plane30 right3 144 8)
theorem part30at144 : batch plane30 right3 144 8 = piece30at144 := by decide +kernel

noncomputable def piece30at152 : Rows := candidate(13312, batch plane30 right3 152 8)
theorem part30at152 : batch plane30 right3 152 8 = piece30at152 := by decide +kernel

noncomputable def piece30at160 : Rows := candidate(13312, batch plane30 right3 160 8)
theorem part30at160 : batch plane30 right3 160 8 = piece30at160 := by decide +kernel

noncomputable def piece30at168 : Rows := candidate(13312, batch plane30 right3 168 8)
theorem part30at168 : batch plane30 right3 168 8 = piece30at168 := by decide +kernel

noncomputable def piece30at176 : Rows := candidate(13312, batch plane30 right3 176 8)
theorem part30at176 : batch plane30 right3 176 8 = piece30at176 := by decide +kernel

noncomputable def piece30at184 : Rows := candidate(13312, batch plane30 right3 184 8)
theorem part30at184 : batch plane30 right3 184 8 = piece30at184 := by decide +kernel

noncomputable def piece30at192 : Rows := candidate(13312, batch plane30 right3 192 8)
theorem part30at192 : batch plane30 right3 192 8 = piece30at192 := by decide +kernel

noncomputable def piece30at200 : Rows := candidate(13312, batch plane30 right3 200 8)
theorem part30at200 : batch plane30 right3 200 8 = piece30at200 := by decide +kernel

noncomputable def piece30at208 : Rows := candidate(13312, batch plane30 right3 208 8)
theorem part30at208 : batch plane30 right3 208 8 = piece30at208 := by decide +kernel

noncomputable def piece30at216 : Rows := candidate(13312, batch plane30 right3 216 8)
theorem part30at216 : batch plane30 right3 216 8 = piece30at216 := by decide +kernel

noncomputable def piece30at224 : Rows := candidate(13312, batch plane30 right3 224 8)
theorem part30at224 : batch plane30 right3 224 8 = piece30at224 := by decide +kernel

noncomputable def piece30at232 : Rows := candidate(13312, batch plane30 right3 232 8)
theorem part30at232 : batch plane30 right3 232 8 = piece30at232 := by decide +kernel

noncomputable def piece30at240 : Rows := candidate(13312, batch plane30 right3 240 8)
theorem part30at240 : batch plane30 right3 240 8 = piece30at240 := by decide +kernel

noncomputable def piece30at248 : Rows := candidate(13312, batch plane30 right3 248 8)
theorem part30at248 : batch plane30 right3 248 8 = piece30at248 := by decide +kernel

def ordered30 : Rows := (((((piece30at0 ++ piece30at8) ++ (piece30at16 ++ piece30at24)) ++ ((piece30at32 ++ piece30at40) ++ (piece30at48 ++ piece30at56))) ++ (((piece30at64 ++ piece30at72) ++ (piece30at80 ++ piece30at88)) ++ ((piece30at96 ++ piece30at104) ++ (piece30at112 ++ piece30at120)))) ++ ((((piece30at128 ++ piece30at136) ++ (piece30at144 ++ piece30at152)) ++ ((piece30at160 ++ piece30at168) ++ (piece30at176 ++ piece30at184))) ++ (((piece30at192 ++ piece30at200) ++ (piece30at208 ++ piece30at216)) ++ ((piece30at224 ++ piece30at232) ++ (piece30at240 ++ piece30at248)))))

theorem done30 : cross30 = permute 3 ordered30 := by
  unfold cross30
  rw [plane30_eq]
  exact contract_batches right3_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part30at0
    part30at8)
    (@batch_join _ _ _ _ 16 8 8
    part30at16
    part30at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part30at32
    part30at40)
    (@batch_join _ _ _ _ 48 8 8
    part30at48
    part30at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part30at64
    part30at72)
    (@batch_join _ _ _ _ 80 8 8
    part30at80
    part30at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part30at96
    part30at104)
    (@batch_join _ _ _ _ 112 8 8
    part30at112
    part30at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part30at128
    part30at136)
    (@batch_join _ _ _ _ 144 8 8
    part30at144
    part30at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part30at160
    part30at168)
    (@batch_join _ _ _ _ 176 8 8
    part30at176
    part30at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part30at192
    part30at200)
    (@batch_join _ _ _ _ 208 8 8
    part30at208
    part30at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part30at224
    part30at232)
    (@batch_join _ _ _ _ 240 8 8
    part30at240
    part30at248)))))

noncomputable def bill30 : Rows := candidate(26624, permute 3 ordered30)
theorem bill30_eq : cross30 = bill30 := by
  rw [done30]
  decide +kernel

theorem pay30 :
    charge 128 cross30 u3 q30 = 668500431839548222423967704335653315889948869556720771537246884436269636256269218925040824056096 := by
  rw [bill30_eq]
  decide +kernel

end SquareBand.Input.Plane
