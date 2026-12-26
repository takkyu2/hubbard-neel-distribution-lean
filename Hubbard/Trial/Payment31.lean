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
def centre31 := quartet 32 3 11 L3p3
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (toggle 1 (tip 2 true) (initial 2)))


noncomputable def stage31ff : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (toggle 1 (tip 2 true) (initial 2))) false))
theorem stage31ff_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (toggle 1 (tip 2 true) (initial 2))) false) stage31ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage31ft : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (toggle 1 (tip 2 true) (initial 2))) true))
theorem stage31ft_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (toggle 1 (tip 2 true) (initial 2))) true) stage31ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage31tf : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (toggle 1 (tip 2 true) (initial 2))) false))
theorem stage31tf_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (toggle 1 (tip 2 true) (initial 2))) false) stage31tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage31tt : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (toggle 1 (tip 2 true) (initial 2))) true))
theorem stage31tt_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (toggle 1 (tip 2 true) (initial 2))) true) stage31tt := by
  unfold singleStage
  decide +kernel

def grid31 (a b : Bool) : Rows :=
  if a then (if b then stage31tt else stage31tf)
  else (if b then stage31ft else stage31ff)

theorem assembled31 :
    centre31 = combine 32 64 11 grid31 ∧
    approved 32 3 11 L3p3 (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (toggle 1 (tip 2 true) (initial 2))) = true := by
  unfold centre31
  rw [left3_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage31ff_ok
  · exact stage31ft_ok
  · exact stage31tf_ok
  · exact stage31tt_ok

noncomputable def plane31 : Rows := candidate(786432, combine 32 64 11 grid31)
theorem plane31_eq : centre31 = plane31 := by
  rw [assembled31.1]
  decide +kernel

theorem middle31 :
    Tape true true (leftPart table false 3) (leftHit table false true 3 (some 1))
      rho0 centre31 :=
  last_tape (a := (some 1)) tapeL3p3 tag1 (tag1.hit 1 (tip 2 true)) (by decide) (by decide) assembled31.2

def cross31 := contractRow 32 3 centre31 R3p3
theorem crossed31 :
    Accurate 3 cross31 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 3) (some 1)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle31 tapeR3p3
    (by decide) (by decide) rfl

noncomputable def piece31at0 : Rows := candidate(13312, batch plane31 right3 0 8)
theorem part31at0 : batch plane31 right3 0 8 = piece31at0 := by decide +kernel

noncomputable def piece31at8 : Rows := candidate(13312, batch plane31 right3 8 8)
theorem part31at8 : batch plane31 right3 8 8 = piece31at8 := by decide +kernel

noncomputable def piece31at16 : Rows := candidate(13312, batch plane31 right3 16 8)
theorem part31at16 : batch plane31 right3 16 8 = piece31at16 := by decide +kernel

noncomputable def piece31at24 : Rows := candidate(13312, batch plane31 right3 24 8)
theorem part31at24 : batch plane31 right3 24 8 = piece31at24 := by decide +kernel

noncomputable def piece31at32 : Rows := candidate(13312, batch plane31 right3 32 8)
theorem part31at32 : batch plane31 right3 32 8 = piece31at32 := by decide +kernel

noncomputable def piece31at40 : Rows := candidate(13312, batch plane31 right3 40 8)
theorem part31at40 : batch plane31 right3 40 8 = piece31at40 := by decide +kernel

noncomputable def piece31at48 : Rows := candidate(13312, batch plane31 right3 48 8)
theorem part31at48 : batch plane31 right3 48 8 = piece31at48 := by decide +kernel

noncomputable def piece31at56 : Rows := candidate(13312, batch plane31 right3 56 8)
theorem part31at56 : batch plane31 right3 56 8 = piece31at56 := by decide +kernel

noncomputable def piece31at64 : Rows := candidate(13312, batch plane31 right3 64 8)
theorem part31at64 : batch plane31 right3 64 8 = piece31at64 := by decide +kernel

noncomputable def piece31at72 : Rows := candidate(13312, batch plane31 right3 72 8)
theorem part31at72 : batch plane31 right3 72 8 = piece31at72 := by decide +kernel

noncomputable def piece31at80 : Rows := candidate(13312, batch plane31 right3 80 8)
theorem part31at80 : batch plane31 right3 80 8 = piece31at80 := by decide +kernel

noncomputable def piece31at88 : Rows := candidate(13312, batch plane31 right3 88 8)
theorem part31at88 : batch plane31 right3 88 8 = piece31at88 := by decide +kernel

noncomputable def piece31at96 : Rows := candidate(13312, batch plane31 right3 96 8)
theorem part31at96 : batch plane31 right3 96 8 = piece31at96 := by decide +kernel

noncomputable def piece31at104 : Rows := candidate(13312, batch plane31 right3 104 8)
theorem part31at104 : batch plane31 right3 104 8 = piece31at104 := by decide +kernel

noncomputable def piece31at112 : Rows := candidate(13312, batch plane31 right3 112 8)
theorem part31at112 : batch plane31 right3 112 8 = piece31at112 := by decide +kernel

noncomputable def piece31at120 : Rows := candidate(13312, batch plane31 right3 120 8)
theorem part31at120 : batch plane31 right3 120 8 = piece31at120 := by decide +kernel

noncomputable def piece31at128 : Rows := candidate(13312, batch plane31 right3 128 8)
theorem part31at128 : batch plane31 right3 128 8 = piece31at128 := by decide +kernel

noncomputable def piece31at136 : Rows := candidate(13312, batch plane31 right3 136 8)
theorem part31at136 : batch plane31 right3 136 8 = piece31at136 := by decide +kernel

noncomputable def piece31at144 : Rows := candidate(13312, batch plane31 right3 144 8)
theorem part31at144 : batch plane31 right3 144 8 = piece31at144 := by decide +kernel

noncomputable def piece31at152 : Rows := candidate(13312, batch plane31 right3 152 8)
theorem part31at152 : batch plane31 right3 152 8 = piece31at152 := by decide +kernel

noncomputable def piece31at160 : Rows := candidate(13312, batch plane31 right3 160 8)
theorem part31at160 : batch plane31 right3 160 8 = piece31at160 := by decide +kernel

noncomputable def piece31at168 : Rows := candidate(13312, batch plane31 right3 168 8)
theorem part31at168 : batch plane31 right3 168 8 = piece31at168 := by decide +kernel

noncomputable def piece31at176 : Rows := candidate(13312, batch plane31 right3 176 8)
theorem part31at176 : batch plane31 right3 176 8 = piece31at176 := by decide +kernel

noncomputable def piece31at184 : Rows := candidate(13312, batch plane31 right3 184 8)
theorem part31at184 : batch plane31 right3 184 8 = piece31at184 := by decide +kernel

noncomputable def piece31at192 : Rows := candidate(13312, batch plane31 right3 192 8)
theorem part31at192 : batch plane31 right3 192 8 = piece31at192 := by decide +kernel

noncomputable def piece31at200 : Rows := candidate(13312, batch plane31 right3 200 8)
theorem part31at200 : batch plane31 right3 200 8 = piece31at200 := by decide +kernel

noncomputable def piece31at208 : Rows := candidate(13312, batch plane31 right3 208 8)
theorem part31at208 : batch plane31 right3 208 8 = piece31at208 := by decide +kernel

noncomputable def piece31at216 : Rows := candidate(13312, batch plane31 right3 216 8)
theorem part31at216 : batch plane31 right3 216 8 = piece31at216 := by decide +kernel

noncomputable def piece31at224 : Rows := candidate(13312, batch plane31 right3 224 8)
theorem part31at224 : batch plane31 right3 224 8 = piece31at224 := by decide +kernel

noncomputable def piece31at232 : Rows := candidate(13312, batch plane31 right3 232 8)
theorem part31at232 : batch plane31 right3 232 8 = piece31at232 := by decide +kernel

noncomputable def piece31at240 : Rows := candidate(13312, batch plane31 right3 240 8)
theorem part31at240 : batch plane31 right3 240 8 = piece31at240 := by decide +kernel

noncomputable def piece31at248 : Rows := candidate(13312, batch plane31 right3 248 8)
theorem part31at248 : batch plane31 right3 248 8 = piece31at248 := by decide +kernel

def ordered31 : Rows := (((((piece31at0 ++ piece31at8) ++ (piece31at16 ++ piece31at24)) ++ ((piece31at32 ++ piece31at40) ++ (piece31at48 ++ piece31at56))) ++ (((piece31at64 ++ piece31at72) ++ (piece31at80 ++ piece31at88)) ++ ((piece31at96 ++ piece31at104) ++ (piece31at112 ++ piece31at120)))) ++ ((((piece31at128 ++ piece31at136) ++ (piece31at144 ++ piece31at152)) ++ ((piece31at160 ++ piece31at168) ++ (piece31at176 ++ piece31at184))) ++ (((piece31at192 ++ piece31at200) ++ (piece31at208 ++ piece31at216)) ++ ((piece31at224 ++ piece31at232) ++ (piece31at240 ++ piece31at248)))))

theorem done31 : cross31 = permute 3 ordered31 := by
  unfold cross31
  rw [plane31_eq]
  exact contract_batches right3_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part31at0
    part31at8)
    (@batch_join _ _ _ _ 16 8 8
    part31at16
    part31at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part31at32
    part31at40)
    (@batch_join _ _ _ _ 48 8 8
    part31at48
    part31at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part31at64
    part31at72)
    (@batch_join _ _ _ _ 80 8 8
    part31at80
    part31at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part31at96
    part31at104)
    (@batch_join _ _ _ _ 112 8 8
    part31at112
    part31at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part31at128
    part31at136)
    (@batch_join _ _ _ _ 144 8 8
    part31at144
    part31at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part31at160
    part31at168)
    (@batch_join _ _ _ _ 176 8 8
    part31at176
    part31at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part31at192
    part31at200)
    (@batch_join _ _ _ _ 208 8 8
    part31at208
    part31at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part31at224
    part31at232)
    (@batch_join _ _ _ _ 240 8 8
    part31at240
    part31at248)))))

noncomputable def bill31 : Rows := candidate(26624, permute 3 ordered31)
theorem bill31_eq : cross31 = bill31 := by
  rw [done31]
  decide +kernel

theorem pay31 :
    charge 128 cross31 u3 q31 = 379884501968501388480651915194816968728477034056165856383919578611046298516897607781758901178016 := by
  rw [bill31_eq]
  decide +kernel

end SquareBand.Input.Plane
