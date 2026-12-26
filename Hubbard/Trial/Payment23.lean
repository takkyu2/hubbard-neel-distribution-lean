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
def centre23 := quartet 32 3 11 L2p3
  (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (initial 2))


noncomputable def stage23ff : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (initial 2)) false))
theorem stage23ff_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (initial 2)) false) stage23ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage23ft : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (initial 2)) true))
theorem stage23ft_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) false) ((openLetters 32 true false raw1 (initial 2)) true) stage23ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage23tf : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (initial 2)) false))
theorem stage23tf_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (initial 2)) false) stage23tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage23tt : Rows := candidate(196608, promote 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (initial 2)) true))
theorem stage23tt_ok :
    singleStage 32 64 11 left2 ((openLetters 32 true false raw1 (initial 2)) true) ((openLetters 32 true false raw1 (initial 2)) true) stage23tt := by
  unfold singleStage
  decide +kernel

def grid23 (a b : Bool) : Rows :=
  if a then (if b then stage23tt else stage23tf)
  else (if b then stage23ft else stage23ff)

theorem assembled23 :
    centre23 = combine 32 64 11 grid23 ∧
    approved 32 3 11 L2p3 (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (initial 2)) = true := by
  unfold centre23
  rw [left2_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage23ff_ok
  · exact stage23ft_ok
  · exact stage23tf_ok
  · exact stage23tt_ok

noncomputable def plane23 : Rows := candidate(786432, combine 32 64 11 grid23)
theorem plane23_eq : centre23 = plane23 := by
  rw [assembled23.1]
  decide +kernel

theorem middle23 :
    Tape true false (leftPart table false 3) (leftHit table false false 3 none)
      rho0 centre23 :=
  last_tape (a := none) tapeL2p3 tag1 tag1 (by decide) (by decide) assembled23.2

def cross23 := contractRow 32 3 centre23 R2p3
theorem crossed23 :
    Accurate 3 cross23 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 3) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle23 tapeR2p3
    (by decide) (by decide) rfl

noncomputable def piece23at0 : Rows := candidate(13312, batch plane23 right2 0 8)
theorem part23at0 : batch plane23 right2 0 8 = piece23at0 := by decide +kernel

noncomputable def piece23at8 : Rows := candidate(13312, batch plane23 right2 8 8)
theorem part23at8 : batch plane23 right2 8 8 = piece23at8 := by decide +kernel

noncomputable def piece23at16 : Rows := candidate(13312, batch plane23 right2 16 8)
theorem part23at16 : batch plane23 right2 16 8 = piece23at16 := by decide +kernel

noncomputable def piece23at24 : Rows := candidate(13312, batch plane23 right2 24 8)
theorem part23at24 : batch plane23 right2 24 8 = piece23at24 := by decide +kernel

noncomputable def piece23at32 : Rows := candidate(13312, batch plane23 right2 32 8)
theorem part23at32 : batch plane23 right2 32 8 = piece23at32 := by decide +kernel

noncomputable def piece23at40 : Rows := candidate(13312, batch plane23 right2 40 8)
theorem part23at40 : batch plane23 right2 40 8 = piece23at40 := by decide +kernel

noncomputable def piece23at48 : Rows := candidate(13312, batch plane23 right2 48 8)
theorem part23at48 : batch plane23 right2 48 8 = piece23at48 := by decide +kernel

noncomputable def piece23at56 : Rows := candidate(13312, batch plane23 right2 56 8)
theorem part23at56 : batch plane23 right2 56 8 = piece23at56 := by decide +kernel

noncomputable def piece23at64 : Rows := candidate(13312, batch plane23 right2 64 8)
theorem part23at64 : batch plane23 right2 64 8 = piece23at64 := by decide +kernel

noncomputable def piece23at72 : Rows := candidate(13312, batch plane23 right2 72 8)
theorem part23at72 : batch plane23 right2 72 8 = piece23at72 := by decide +kernel

noncomputable def piece23at80 : Rows := candidate(13312, batch plane23 right2 80 8)
theorem part23at80 : batch plane23 right2 80 8 = piece23at80 := by decide +kernel

noncomputable def piece23at88 : Rows := candidate(13312, batch plane23 right2 88 8)
theorem part23at88 : batch plane23 right2 88 8 = piece23at88 := by decide +kernel

noncomputable def piece23at96 : Rows := candidate(13312, batch plane23 right2 96 8)
theorem part23at96 : batch plane23 right2 96 8 = piece23at96 := by decide +kernel

noncomputable def piece23at104 : Rows := candidate(13312, batch plane23 right2 104 8)
theorem part23at104 : batch plane23 right2 104 8 = piece23at104 := by decide +kernel

noncomputable def piece23at112 : Rows := candidate(13312, batch plane23 right2 112 8)
theorem part23at112 : batch plane23 right2 112 8 = piece23at112 := by decide +kernel

noncomputable def piece23at120 : Rows := candidate(13312, batch plane23 right2 120 8)
theorem part23at120 : batch plane23 right2 120 8 = piece23at120 := by decide +kernel

noncomputable def piece23at128 : Rows := candidate(13312, batch plane23 right2 128 8)
theorem part23at128 : batch plane23 right2 128 8 = piece23at128 := by decide +kernel

noncomputable def piece23at136 : Rows := candidate(13312, batch plane23 right2 136 8)
theorem part23at136 : batch plane23 right2 136 8 = piece23at136 := by decide +kernel

noncomputable def piece23at144 : Rows := candidate(13312, batch plane23 right2 144 8)
theorem part23at144 : batch plane23 right2 144 8 = piece23at144 := by decide +kernel

noncomputable def piece23at152 : Rows := candidate(13312, batch plane23 right2 152 8)
theorem part23at152 : batch plane23 right2 152 8 = piece23at152 := by decide +kernel

noncomputable def piece23at160 : Rows := candidate(13312, batch plane23 right2 160 8)
theorem part23at160 : batch plane23 right2 160 8 = piece23at160 := by decide +kernel

noncomputable def piece23at168 : Rows := candidate(13312, batch plane23 right2 168 8)
theorem part23at168 : batch plane23 right2 168 8 = piece23at168 := by decide +kernel

noncomputable def piece23at176 : Rows := candidate(13312, batch plane23 right2 176 8)
theorem part23at176 : batch plane23 right2 176 8 = piece23at176 := by decide +kernel

noncomputable def piece23at184 : Rows := candidate(13312, batch plane23 right2 184 8)
theorem part23at184 : batch plane23 right2 184 8 = piece23at184 := by decide +kernel

noncomputable def piece23at192 : Rows := candidate(13312, batch plane23 right2 192 8)
theorem part23at192 : batch plane23 right2 192 8 = piece23at192 := by decide +kernel

noncomputable def piece23at200 : Rows := candidate(13312, batch plane23 right2 200 8)
theorem part23at200 : batch plane23 right2 200 8 = piece23at200 := by decide +kernel

noncomputable def piece23at208 : Rows := candidate(13312, batch plane23 right2 208 8)
theorem part23at208 : batch plane23 right2 208 8 = piece23at208 := by decide +kernel

noncomputable def piece23at216 : Rows := candidate(13312, batch plane23 right2 216 8)
theorem part23at216 : batch plane23 right2 216 8 = piece23at216 := by decide +kernel

noncomputable def piece23at224 : Rows := candidate(13312, batch plane23 right2 224 8)
theorem part23at224 : batch plane23 right2 224 8 = piece23at224 := by decide +kernel

noncomputable def piece23at232 : Rows := candidate(13312, batch plane23 right2 232 8)
theorem part23at232 : batch plane23 right2 232 8 = piece23at232 := by decide +kernel

noncomputable def piece23at240 : Rows := candidate(13312, batch plane23 right2 240 8)
theorem part23at240 : batch plane23 right2 240 8 = piece23at240 := by decide +kernel

noncomputable def piece23at248 : Rows := candidate(13312, batch plane23 right2 248 8)
theorem part23at248 : batch plane23 right2 248 8 = piece23at248 := by decide +kernel

def ordered23 : Rows := (((((piece23at0 ++ piece23at8) ++ (piece23at16 ++ piece23at24)) ++ ((piece23at32 ++ piece23at40) ++ (piece23at48 ++ piece23at56))) ++ (((piece23at64 ++ piece23at72) ++ (piece23at80 ++ piece23at88)) ++ ((piece23at96 ++ piece23at104) ++ (piece23at112 ++ piece23at120)))) ++ ((((piece23at128 ++ piece23at136) ++ (piece23at144 ++ piece23at152)) ++ ((piece23at160 ++ piece23at168) ++ (piece23at176 ++ piece23at184))) ++ (((piece23at192 ++ piece23at200) ++ (piece23at208 ++ piece23at216)) ++ ((piece23at224 ++ piece23at232) ++ (piece23at240 ++ piece23at248)))))

theorem done23 : cross23 = permute 3 ordered23 := by
  unfold cross23
  rw [plane23_eq]
  exact contract_batches right2_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part23at0
    part23at8)
    (@batch_join _ _ _ _ 16 8 8
    part23at16
    part23at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part23at32
    part23at40)
    (@batch_join _ _ _ _ 48 8 8
    part23at48
    part23at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part23at64
    part23at72)
    (@batch_join _ _ _ _ 80 8 8
    part23at80
    part23at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part23at96
    part23at104)
    (@batch_join _ _ _ _ 112 8 8
    part23at112
    part23at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part23at128
    part23at136)
    (@batch_join _ _ _ _ 144 8 8
    part23at144
    part23at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part23at160
    part23at168)
    (@batch_join _ _ _ _ 176 8 8
    part23at176
    part23at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part23at192
    part23at200)
    (@batch_join _ _ _ _ 208 8 8
    part23at208
    part23at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part23at224
    part23at232)
    (@batch_join _ _ _ _ 240 8 8
    part23at240
    part23at248)))))

noncomputable def bill23 : Rows := candidate(26624, permute 3 ordered23)
theorem bill23_eq : cross23 = bill23 := by
  rw [done23]
  decide +kernel

theorem pay23 :
    charge 128 cross23 u2 round20 = 167105939023876422850263310738654574907693343252254070779835414058413320699239194548026827772961 ∧
    charge 128 cross23 u2 round21 = 94890421398013611088435666780898930690746900576075725524010016305417781741065428134009480302624 ∧
    charge 128 cross23 u2 round22 = 94867577376957010727617574507049487346784682493478618495327576529171298264989261710079003391813 := by
  rw [bill23_eq]
  decide +kernel

end SquareBand.Input.Plane
