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
def centre20 := quartet 32 3 11 L2p3
  (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (toggle 0 (tip 2 false) (initial 2)))


noncomputable def stage20ff : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (toggle 0 (tip 2 false) (initial 2))) false))
theorem stage20ff_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (toggle 0 (tip 2 false) (initial 2))) false) stage20ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage20ft : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (toggle 0 (tip 2 false) (initial 2))) true))
theorem stage20ft_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (toggle 0 (tip 2 false) (initial 2))) true) stage20ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage20tf : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (toggle 0 (tip 2 false) (initial 2))) false))
theorem stage20tf_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (toggle 0 (tip 2 false) (initial 2))) false) stage20tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage20tt : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (toggle 0 (tip 2 false) (initial 2))) true))
theorem stage20tt_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (toggle 0 (tip 2 false) (initial 2))) true) stage20tt := by
  unfold singleStage
  decide +kernel

def grid20 (a b : Bool) : Rows :=
  if a then (if b then stage20tt else stage20tf)
  else (if b then stage20ft else stage20ff)

theorem assembled20 :
    centre20 = combine 32 64 11 grid20 ∧
    approved 32 3 11 L2p3 (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (toggle 0 (tip 2 false) (initial 2))) = true := by
  unfold centre20
  rw [left2_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage20ff_ok
  · exact stage20ft_ok
  · exact stage20tf_ok
  · exact stage20tt_ok

noncomputable def plane20 : Rows := candidate(786432, combine 32 64 11 grid20)
theorem plane20_eq : centre20 = plane20 := by
  rw [assembled20.1]
  decide +kernel

theorem middle20 :
    Tape true false (leftPart table false 3) (leftHit table false false 3 (some 0))
      rho0 centre20 :=
  last_tape (a := (some 0)) tapeL2p3 tag1 (tag1.hit 0 (tip 2 false)) (by decide) (by decide) assembled20.2

def cross20 := contractRow 32 3 centre20 R2p3
theorem crossed20 :
    Accurate 3 cross20 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 3) (some 0)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle20 tapeR2p3
    (by decide) (by decide) rfl

noncomputable def piece20at0 : Rows := candidate(13312, batch plane20 right2 0 8)
theorem part20at0 : batch plane20 right2 0 8 = piece20at0 := by decide +kernel

noncomputable def piece20at8 : Rows := candidate(13312, batch plane20 right2 8 8)
theorem part20at8 : batch plane20 right2 8 8 = piece20at8 := by decide +kernel

noncomputable def piece20at16 : Rows := candidate(13312, batch plane20 right2 16 8)
theorem part20at16 : batch plane20 right2 16 8 = piece20at16 := by decide +kernel

noncomputable def piece20at24 : Rows := candidate(13312, batch plane20 right2 24 8)
theorem part20at24 : batch plane20 right2 24 8 = piece20at24 := by decide +kernel

noncomputable def piece20at32 : Rows := candidate(13312, batch plane20 right2 32 8)
theorem part20at32 : batch plane20 right2 32 8 = piece20at32 := by decide +kernel

noncomputable def piece20at40 : Rows := candidate(13312, batch plane20 right2 40 8)
theorem part20at40 : batch plane20 right2 40 8 = piece20at40 := by decide +kernel

noncomputable def piece20at48 : Rows := candidate(13312, batch plane20 right2 48 8)
theorem part20at48 : batch plane20 right2 48 8 = piece20at48 := by decide +kernel

noncomputable def piece20at56 : Rows := candidate(13312, batch plane20 right2 56 8)
theorem part20at56 : batch plane20 right2 56 8 = piece20at56 := by decide +kernel

noncomputable def piece20at64 : Rows := candidate(13312, batch plane20 right2 64 8)
theorem part20at64 : batch plane20 right2 64 8 = piece20at64 := by decide +kernel

noncomputable def piece20at72 : Rows := candidate(13312, batch plane20 right2 72 8)
theorem part20at72 : batch plane20 right2 72 8 = piece20at72 := by decide +kernel

noncomputable def piece20at80 : Rows := candidate(13312, batch plane20 right2 80 8)
theorem part20at80 : batch plane20 right2 80 8 = piece20at80 := by decide +kernel

noncomputable def piece20at88 : Rows := candidate(13312, batch plane20 right2 88 8)
theorem part20at88 : batch plane20 right2 88 8 = piece20at88 := by decide +kernel

noncomputable def piece20at96 : Rows := candidate(13312, batch plane20 right2 96 8)
theorem part20at96 : batch plane20 right2 96 8 = piece20at96 := by decide +kernel

noncomputable def piece20at104 : Rows := candidate(13312, batch plane20 right2 104 8)
theorem part20at104 : batch plane20 right2 104 8 = piece20at104 := by decide +kernel

noncomputable def piece20at112 : Rows := candidate(13312, batch plane20 right2 112 8)
theorem part20at112 : batch plane20 right2 112 8 = piece20at112 := by decide +kernel

noncomputable def piece20at120 : Rows := candidate(13312, batch plane20 right2 120 8)
theorem part20at120 : batch plane20 right2 120 8 = piece20at120 := by decide +kernel

noncomputable def piece20at128 : Rows := candidate(13312, batch plane20 right2 128 8)
theorem part20at128 : batch plane20 right2 128 8 = piece20at128 := by decide +kernel

noncomputable def piece20at136 : Rows := candidate(13312, batch plane20 right2 136 8)
theorem part20at136 : batch plane20 right2 136 8 = piece20at136 := by decide +kernel

noncomputable def piece20at144 : Rows := candidate(13312, batch plane20 right2 144 8)
theorem part20at144 : batch plane20 right2 144 8 = piece20at144 := by decide +kernel

noncomputable def piece20at152 : Rows := candidate(13312, batch plane20 right2 152 8)
theorem part20at152 : batch plane20 right2 152 8 = piece20at152 := by decide +kernel

noncomputable def piece20at160 : Rows := candidate(13312, batch plane20 right2 160 8)
theorem part20at160 : batch plane20 right2 160 8 = piece20at160 := by decide +kernel

noncomputable def piece20at168 : Rows := candidate(13312, batch plane20 right2 168 8)
theorem part20at168 : batch plane20 right2 168 8 = piece20at168 := by decide +kernel

noncomputable def piece20at176 : Rows := candidate(13312, batch plane20 right2 176 8)
theorem part20at176 : batch plane20 right2 176 8 = piece20at176 := by decide +kernel

noncomputable def piece20at184 : Rows := candidate(13312, batch plane20 right2 184 8)
theorem part20at184 : batch plane20 right2 184 8 = piece20at184 := by decide +kernel

noncomputable def piece20at192 : Rows := candidate(13312, batch plane20 right2 192 8)
theorem part20at192 : batch plane20 right2 192 8 = piece20at192 := by decide +kernel

noncomputable def piece20at200 : Rows := candidate(13312, batch plane20 right2 200 8)
theorem part20at200 : batch plane20 right2 200 8 = piece20at200 := by decide +kernel

noncomputable def piece20at208 : Rows := candidate(13312, batch plane20 right2 208 8)
theorem part20at208 : batch plane20 right2 208 8 = piece20at208 := by decide +kernel

noncomputable def piece20at216 : Rows := candidate(13312, batch plane20 right2 216 8)
theorem part20at216 : batch plane20 right2 216 8 = piece20at216 := by decide +kernel

noncomputable def piece20at224 : Rows := candidate(13312, batch plane20 right2 224 8)
theorem part20at224 : batch plane20 right2 224 8 = piece20at224 := by decide +kernel

noncomputable def piece20at232 : Rows := candidate(13312, batch plane20 right2 232 8)
theorem part20at232 : batch plane20 right2 232 8 = piece20at232 := by decide +kernel

noncomputable def piece20at240 : Rows := candidate(13312, batch plane20 right2 240 8)
theorem part20at240 : batch plane20 right2 240 8 = piece20at240 := by decide +kernel

noncomputable def piece20at248 : Rows := candidate(13312, batch plane20 right2 248 8)
theorem part20at248 : batch plane20 right2 248 8 = piece20at248 := by decide +kernel

def ordered20 : Rows := (((((piece20at0 ++ piece20at8) ++ (piece20at16 ++ piece20at24)) ++ ((piece20at32 ++ piece20at40) ++ (piece20at48 ++ piece20at56))) ++ (((piece20at64 ++ piece20at72) ++ (piece20at80 ++ piece20at88)) ++ ((piece20at96 ++ piece20at104) ++ (piece20at112 ++ piece20at120)))) ++ ((((piece20at128 ++ piece20at136) ++ (piece20at144 ++ piece20at152)) ++ ((piece20at160 ++ piece20at168) ++ (piece20at176 ++ piece20at184))) ++ (((piece20at192 ++ piece20at200) ++ (piece20at208 ++ piece20at216)) ++ ((piece20at224 ++ piece20at232) ++ (piece20at240 ++ piece20at248)))))

theorem done20 : cross20 = permute 3 ordered20 := by
  unfold cross20
  rw [plane20_eq]
  exact contract_batches right2_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part20at0
    part20at8)
    (@batch_join _ _ _ _ 16 8 8
    part20at16
    part20at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part20at32
    part20at40)
    (@batch_join _ _ _ _ 48 8 8
    part20at48
    part20at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part20at64
    part20at72)
    (@batch_join _ _ _ _ 80 8 8
    part20at80
    part20at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part20at96
    part20at104)
    (@batch_join _ _ _ _ 112 8 8
    part20at112
    part20at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part20at128
    part20at136)
    (@batch_join _ _ _ _ 144 8 8
    part20at144
    part20at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part20at160
    part20at168)
    (@batch_join _ _ _ _ 176 8 8
    part20at176
    part20at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part20at192
    part20at200)
    (@batch_join _ _ _ _ 208 8 8
    part20at208
    part20at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part20at224
    part20at232)
    (@batch_join _ _ _ _ 240 8 8
    part20at240
    part20at248)))))

noncomputable def bill20 : Rows := candidate(26624, permute 3 ordered20)
theorem bill20_eq : cross20 = bill20 := by
  rw [done20]
  decide +kernel

theorem pay20 :
    charge 128 cross20 u2 q20 = 668423756095507113156966251606070846946698022973578042909682496228641305469850689210144621111478 := by
  rw [bill20_eq]
  decide +kernel

end SquareBand.Input.Plane
