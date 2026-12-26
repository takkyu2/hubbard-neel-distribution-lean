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
def centre21 := quartet 32 3 11 L2p3
  (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (toggle 1 (tip 2 false) (initial 2)))


noncomputable def stage21ff : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (toggle 1 (tip 2 false) (initial 2))) false))
theorem stage21ff_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (toggle 1 (tip 2 false) (initial 2))) false) stage21ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage21ft : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (toggle 1 (tip 2 false) (initial 2))) true))
theorem stage21ft_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (toggle 1 (tip 2 false) (initial 2))) true) stage21ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage21tf : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (toggle 1 (tip 2 false) (initial 2))) false))
theorem stage21tf_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (toggle 1 (tip 2 false) (initial 2))) false) stage21tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage21tt : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (toggle 1 (tip 2 false) (initial 2))) true))
theorem stage21tt_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (toggle 1 (tip 2 false) (initial 2))) true) stage21tt := by
  unfold singleStage
  decide +kernel

def grid21 (a b : Bool) : Rows :=
  if a then (if b then stage21tt else stage21tf)
  else (if b then stage21ft else stage21ff)

theorem assembled21 :
    centre21 = combine 32 64 11 grid21 ∧
    approved 32 3 11 L2p3 (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (toggle 1 (tip 2 false) (initial 2))) = true := by
  unfold centre21
  rw [left2_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage21ff_ok
  · exact stage21ft_ok
  · exact stage21tf_ok
  · exact stage21tt_ok

noncomputable def plane21 : Rows := candidate(786432, combine 32 64 11 grid21)
theorem plane21_eq : centre21 = plane21 := by
  rw [assembled21.1]
  decide +kernel

theorem middle21 :
    Tape true false (leftPart table false 3) (leftHit table false false 3 (some 1))
      rho0 centre21 :=
  last_tape (a := (some 1)) tapeL2p3 tag1 (tag1.hit 1 (tip 2 false)) (by decide) (by decide) assembled21.2

def cross21 := contractRow 32 3 centre21 R2p3
theorem crossed21 :
    Accurate 3 cross21 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 3) (some 1)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle21 tapeR2p3
    (by decide) (by decide) rfl

noncomputable def piece21at0 : Rows := candidate(13312, batch plane21 right2 0 8)
theorem part21at0 : batch plane21 right2 0 8 = piece21at0 := by decide +kernel

noncomputable def piece21at8 : Rows := candidate(13312, batch plane21 right2 8 8)
theorem part21at8 : batch plane21 right2 8 8 = piece21at8 := by decide +kernel

noncomputable def piece21at16 : Rows := candidate(13312, batch plane21 right2 16 8)
theorem part21at16 : batch plane21 right2 16 8 = piece21at16 := by decide +kernel

noncomputable def piece21at24 : Rows := candidate(13312, batch plane21 right2 24 8)
theorem part21at24 : batch plane21 right2 24 8 = piece21at24 := by decide +kernel

noncomputable def piece21at32 : Rows := candidate(13312, batch plane21 right2 32 8)
theorem part21at32 : batch plane21 right2 32 8 = piece21at32 := by decide +kernel

noncomputable def piece21at40 : Rows := candidate(13312, batch plane21 right2 40 8)
theorem part21at40 : batch plane21 right2 40 8 = piece21at40 := by decide +kernel

noncomputable def piece21at48 : Rows := candidate(13312, batch plane21 right2 48 8)
theorem part21at48 : batch plane21 right2 48 8 = piece21at48 := by decide +kernel

noncomputable def piece21at56 : Rows := candidate(13312, batch plane21 right2 56 8)
theorem part21at56 : batch plane21 right2 56 8 = piece21at56 := by decide +kernel

noncomputable def piece21at64 : Rows := candidate(13312, batch plane21 right2 64 8)
theorem part21at64 : batch plane21 right2 64 8 = piece21at64 := by decide +kernel

noncomputable def piece21at72 : Rows := candidate(13312, batch plane21 right2 72 8)
theorem part21at72 : batch plane21 right2 72 8 = piece21at72 := by decide +kernel

noncomputable def piece21at80 : Rows := candidate(13312, batch plane21 right2 80 8)
theorem part21at80 : batch plane21 right2 80 8 = piece21at80 := by decide +kernel

noncomputable def piece21at88 : Rows := candidate(13312, batch plane21 right2 88 8)
theorem part21at88 : batch plane21 right2 88 8 = piece21at88 := by decide +kernel

noncomputable def piece21at96 : Rows := candidate(13312, batch plane21 right2 96 8)
theorem part21at96 : batch plane21 right2 96 8 = piece21at96 := by decide +kernel

noncomputable def piece21at104 : Rows := candidate(13312, batch plane21 right2 104 8)
theorem part21at104 : batch plane21 right2 104 8 = piece21at104 := by decide +kernel

noncomputable def piece21at112 : Rows := candidate(13312, batch plane21 right2 112 8)
theorem part21at112 : batch plane21 right2 112 8 = piece21at112 := by decide +kernel

noncomputable def piece21at120 : Rows := candidate(13312, batch plane21 right2 120 8)
theorem part21at120 : batch plane21 right2 120 8 = piece21at120 := by decide +kernel

noncomputable def piece21at128 : Rows := candidate(13312, batch plane21 right2 128 8)
theorem part21at128 : batch plane21 right2 128 8 = piece21at128 := by decide +kernel

noncomputable def piece21at136 : Rows := candidate(13312, batch plane21 right2 136 8)
theorem part21at136 : batch plane21 right2 136 8 = piece21at136 := by decide +kernel

noncomputable def piece21at144 : Rows := candidate(13312, batch plane21 right2 144 8)
theorem part21at144 : batch plane21 right2 144 8 = piece21at144 := by decide +kernel

noncomputable def piece21at152 : Rows := candidate(13312, batch plane21 right2 152 8)
theorem part21at152 : batch plane21 right2 152 8 = piece21at152 := by decide +kernel

noncomputable def piece21at160 : Rows := candidate(13312, batch plane21 right2 160 8)
theorem part21at160 : batch plane21 right2 160 8 = piece21at160 := by decide +kernel

noncomputable def piece21at168 : Rows := candidate(13312, batch plane21 right2 168 8)
theorem part21at168 : batch plane21 right2 168 8 = piece21at168 := by decide +kernel

noncomputable def piece21at176 : Rows := candidate(13312, batch plane21 right2 176 8)
theorem part21at176 : batch plane21 right2 176 8 = piece21at176 := by decide +kernel

noncomputable def piece21at184 : Rows := candidate(13312, batch plane21 right2 184 8)
theorem part21at184 : batch plane21 right2 184 8 = piece21at184 := by decide +kernel

noncomputable def piece21at192 : Rows := candidate(13312, batch plane21 right2 192 8)
theorem part21at192 : batch plane21 right2 192 8 = piece21at192 := by decide +kernel

noncomputable def piece21at200 : Rows := candidate(13312, batch plane21 right2 200 8)
theorem part21at200 : batch plane21 right2 200 8 = piece21at200 := by decide +kernel

noncomputable def piece21at208 : Rows := candidate(13312, batch plane21 right2 208 8)
theorem part21at208 : batch plane21 right2 208 8 = piece21at208 := by decide +kernel

noncomputable def piece21at216 : Rows := candidate(13312, batch plane21 right2 216 8)
theorem part21at216 : batch plane21 right2 216 8 = piece21at216 := by decide +kernel

noncomputable def piece21at224 : Rows := candidate(13312, batch plane21 right2 224 8)
theorem part21at224 : batch plane21 right2 224 8 = piece21at224 := by decide +kernel

noncomputable def piece21at232 : Rows := candidate(13312, batch plane21 right2 232 8)
theorem part21at232 : batch plane21 right2 232 8 = piece21at232 := by decide +kernel

noncomputable def piece21at240 : Rows := candidate(13312, batch plane21 right2 240 8)
theorem part21at240 : batch plane21 right2 240 8 = piece21at240 := by decide +kernel

noncomputable def piece21at248 : Rows := candidate(13312, batch plane21 right2 248 8)
theorem part21at248 : batch plane21 right2 248 8 = piece21at248 := by decide +kernel

def ordered21 : Rows := (((((piece21at0 ++ piece21at8) ++ (piece21at16 ++ piece21at24)) ++ ((piece21at32 ++ piece21at40) ++ (piece21at48 ++ piece21at56))) ++ (((piece21at64 ++ piece21at72) ++ (piece21at80 ++ piece21at88)) ++ ((piece21at96 ++ piece21at104) ++ (piece21at112 ++ piece21at120)))) ++ ((((piece21at128 ++ piece21at136) ++ (piece21at144 ++ piece21at152)) ++ ((piece21at160 ++ piece21at168) ++ (piece21at176 ++ piece21at184))) ++ (((piece21at192 ++ piece21at200) ++ (piece21at208 ++ piece21at216)) ++ ((piece21at224 ++ piece21at232) ++ (piece21at240 ++ piece21at248)))))

theorem done21 : cross21 = permute 3 ordered21 := by
  unfold cross21
  rw [plane21_eq]
  exact contract_batches right2_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part21at0
    part21at8)
    (@batch_join _ _ _ _ 16 8 8
    part21at16
    part21at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part21at32
    part21at40)
    (@batch_join _ _ _ _ 48 8 8
    part21at48
    part21at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part21at64
    part21at72)
    (@batch_join _ _ _ _ 80 8 8
    part21at80
    part21at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part21at96
    part21at104)
    (@batch_join _ _ _ _ 112 8 8
    part21at112
    part21at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part21at128
    part21at136)
    (@batch_join _ _ _ _ 144 8 8
    part21at144
    part21at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part21at160
    part21at168)
    (@batch_join _ _ _ _ 176 8 8
    part21at176
    part21at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part21at192
    part21at200)
    (@batch_join _ _ _ _ 208 8 8
    part21at208
    part21at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part21at224
    part21at232)
    (@batch_join _ _ _ _ 240 8 8
    part21at240
    part21at248)))))

noncomputable def bill21 : Rows := candidate(26624, permute 3 ordered21)
theorem bill21_eq : cross21 = bill21 := by
  rw [done21]
  decide +kernel

theorem pay21 :
    charge 128 cross21 u2 q21 = 379561685592054379173655075271741160333974497605034772143200929722899949117222798698271128178540 := by
  rw [bill21_eq]
  decide +kernel

end SquareBand.Input.Plane
