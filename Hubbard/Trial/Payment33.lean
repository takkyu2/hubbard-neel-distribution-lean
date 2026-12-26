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
def centre33 := quartet 32 3 11 L3p3
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (initial 2))


noncomputable def stage33ff : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (initial 2)) false))
theorem stage33ff_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (initial 2)) false) stage33ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage33ft : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (initial 2)) true))
theorem stage33ft_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) false) ((openLetters 32 true true raw1 (initial 2)) true) stage33ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage33tf : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (initial 2)) false))
theorem stage33tf_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (initial 2)) false) stage33tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage33tt : Rows := candidate(196608, promote 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (initial 2)) true))
theorem stage33tt_ok :
    singleStage 32 64 11 left3 ((openLetters 32 true true raw1 (initial 2)) true) ((openLetters 32 true true raw1 (initial 2)) true) stage33tt := by
  unfold singleStage
  decide +kernel

def grid33 (a b : Bool) : Rows :=
  if a then (if b then stage33tt else stage33tf)
  else (if b then stage33ft else stage33ff)

theorem assembled33 :
    centre33 = combine 32 64 11 grid33 ∧
    approved 32 3 11 L3p3 (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (initial 2)) = true := by
  unfold centre33
  rw [left3_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage33ff_ok
  · exact stage33ft_ok
  · exact stage33tf_ok
  · exact stage33tt_ok

noncomputable def plane33 : Rows := candidate(786432, combine 32 64 11 grid33)
theorem plane33_eq : centre33 = plane33 := by
  rw [assembled33.1]
  decide +kernel

theorem middle33 :
    Tape true true (leftPart table false 3) (leftHit table false true 3 none)
      rho0 centre33 :=
  last_tape (a := none) tapeL3p3 tag1 tag1 (by decide) (by decide) assembled33.2

def cross33 := contractRow 32 3 centre33 R3p3
theorem crossed33 :
    Accurate 3 cross33 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 3) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle33 tapeR3p3
    (by decide) (by decide) rfl

noncomputable def piece33at0 : Rows := candidate(13312, batch plane33 right3 0 8)
theorem part33at0 : batch plane33 right3 0 8 = piece33at0 := by decide +kernel

noncomputable def piece33at8 : Rows := candidate(13312, batch plane33 right3 8 8)
theorem part33at8 : batch plane33 right3 8 8 = piece33at8 := by decide +kernel

noncomputable def piece33at16 : Rows := candidate(13312, batch plane33 right3 16 8)
theorem part33at16 : batch plane33 right3 16 8 = piece33at16 := by decide +kernel

noncomputable def piece33at24 : Rows := candidate(13312, batch plane33 right3 24 8)
theorem part33at24 : batch plane33 right3 24 8 = piece33at24 := by decide +kernel

noncomputable def piece33at32 : Rows := candidate(13312, batch plane33 right3 32 8)
theorem part33at32 : batch plane33 right3 32 8 = piece33at32 := by decide +kernel

noncomputable def piece33at40 : Rows := candidate(13312, batch plane33 right3 40 8)
theorem part33at40 : batch plane33 right3 40 8 = piece33at40 := by decide +kernel

noncomputable def piece33at48 : Rows := candidate(13312, batch plane33 right3 48 8)
theorem part33at48 : batch plane33 right3 48 8 = piece33at48 := by decide +kernel

noncomputable def piece33at56 : Rows := candidate(13312, batch plane33 right3 56 8)
theorem part33at56 : batch plane33 right3 56 8 = piece33at56 := by decide +kernel

noncomputable def piece33at64 : Rows := candidate(13312, batch plane33 right3 64 8)
theorem part33at64 : batch plane33 right3 64 8 = piece33at64 := by decide +kernel

noncomputable def piece33at72 : Rows := candidate(13312, batch plane33 right3 72 8)
theorem part33at72 : batch plane33 right3 72 8 = piece33at72 := by decide +kernel

noncomputable def piece33at80 : Rows := candidate(13312, batch plane33 right3 80 8)
theorem part33at80 : batch plane33 right3 80 8 = piece33at80 := by decide +kernel

noncomputable def piece33at88 : Rows := candidate(13312, batch plane33 right3 88 8)
theorem part33at88 : batch plane33 right3 88 8 = piece33at88 := by decide +kernel

noncomputable def piece33at96 : Rows := candidate(13312, batch plane33 right3 96 8)
theorem part33at96 : batch plane33 right3 96 8 = piece33at96 := by decide +kernel

noncomputable def piece33at104 : Rows := candidate(13312, batch plane33 right3 104 8)
theorem part33at104 : batch plane33 right3 104 8 = piece33at104 := by decide +kernel

noncomputable def piece33at112 : Rows := candidate(13312, batch plane33 right3 112 8)
theorem part33at112 : batch plane33 right3 112 8 = piece33at112 := by decide +kernel

noncomputable def piece33at120 : Rows := candidate(13312, batch plane33 right3 120 8)
theorem part33at120 : batch plane33 right3 120 8 = piece33at120 := by decide +kernel

noncomputable def piece33at128 : Rows := candidate(13312, batch plane33 right3 128 8)
theorem part33at128 : batch plane33 right3 128 8 = piece33at128 := by decide +kernel

noncomputable def piece33at136 : Rows := candidate(13312, batch plane33 right3 136 8)
theorem part33at136 : batch plane33 right3 136 8 = piece33at136 := by decide +kernel

noncomputable def piece33at144 : Rows := candidate(13312, batch plane33 right3 144 8)
theorem part33at144 : batch plane33 right3 144 8 = piece33at144 := by decide +kernel

noncomputable def piece33at152 : Rows := candidate(13312, batch plane33 right3 152 8)
theorem part33at152 : batch plane33 right3 152 8 = piece33at152 := by decide +kernel

noncomputable def piece33at160 : Rows := candidate(13312, batch plane33 right3 160 8)
theorem part33at160 : batch plane33 right3 160 8 = piece33at160 := by decide +kernel

noncomputable def piece33at168 : Rows := candidate(13312, batch plane33 right3 168 8)
theorem part33at168 : batch plane33 right3 168 8 = piece33at168 := by decide +kernel

noncomputable def piece33at176 : Rows := candidate(13312, batch plane33 right3 176 8)
theorem part33at176 : batch plane33 right3 176 8 = piece33at176 := by decide +kernel

noncomputable def piece33at184 : Rows := candidate(13312, batch plane33 right3 184 8)
theorem part33at184 : batch plane33 right3 184 8 = piece33at184 := by decide +kernel

noncomputable def piece33at192 : Rows := candidate(13312, batch plane33 right3 192 8)
theorem part33at192 : batch plane33 right3 192 8 = piece33at192 := by decide +kernel

noncomputable def piece33at200 : Rows := candidate(13312, batch plane33 right3 200 8)
theorem part33at200 : batch plane33 right3 200 8 = piece33at200 := by decide +kernel

noncomputable def piece33at208 : Rows := candidate(13312, batch plane33 right3 208 8)
theorem part33at208 : batch plane33 right3 208 8 = piece33at208 := by decide +kernel

noncomputable def piece33at216 : Rows := candidate(13312, batch plane33 right3 216 8)
theorem part33at216 : batch plane33 right3 216 8 = piece33at216 := by decide +kernel

noncomputable def piece33at224 : Rows := candidate(13312, batch plane33 right3 224 8)
theorem part33at224 : batch plane33 right3 224 8 = piece33at224 := by decide +kernel

noncomputable def piece33at232 : Rows := candidate(13312, batch plane33 right3 232 8)
theorem part33at232 : batch plane33 right3 232 8 = piece33at232 := by decide +kernel

noncomputable def piece33at240 : Rows := candidate(13312, batch plane33 right3 240 8)
theorem part33at240 : batch plane33 right3 240 8 = piece33at240 := by decide +kernel

noncomputable def piece33at248 : Rows := candidate(13312, batch plane33 right3 248 8)
theorem part33at248 : batch plane33 right3 248 8 = piece33at248 := by decide +kernel

def ordered33 : Rows := (((((piece33at0 ++ piece33at8) ++ (piece33at16 ++ piece33at24)) ++ ((piece33at32 ++ piece33at40) ++ (piece33at48 ++ piece33at56))) ++ (((piece33at64 ++ piece33at72) ++ (piece33at80 ++ piece33at88)) ++ ((piece33at96 ++ piece33at104) ++ (piece33at112 ++ piece33at120)))) ++ ((((piece33at128 ++ piece33at136) ++ (piece33at144 ++ piece33at152)) ++ ((piece33at160 ++ piece33at168) ++ (piece33at176 ++ piece33at184))) ++ (((piece33at192 ++ piece33at200) ++ (piece33at208 ++ piece33at216)) ++ ((piece33at224 ++ piece33at232) ++ (piece33at240 ++ piece33at248)))))

theorem done33 : cross33 = permute 3 ordered33 := by
  unfold cross33
  rw [plane33_eq]
  exact contract_batches right3_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part33at0
    part33at8)
    (@batch_join _ _ _ _ 16 8 8
    part33at16
    part33at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part33at32
    part33at40)
    (@batch_join _ _ _ _ 48 8 8
    part33at48
    part33at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part33at64
    part33at72)
    (@batch_join _ _ _ _ 80 8 8
    part33at80
    part33at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part33at96
    part33at104)
    (@batch_join _ _ _ _ 112 8 8
    part33at112
    part33at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part33at128
    part33at136)
    (@batch_join _ _ _ _ 144 8 8
    part33at144
    part33at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part33at160
    part33at168)
    (@batch_join _ _ _ _ 176 8 8
    part33at176
    part33at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part33at192
    part33at200)
    (@batch_join _ _ _ _ 208 8 8
    part33at208
    part33at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part33at224
    part33at232)
    (@batch_join _ _ _ _ 240 8 8
    part33at240
    part33at248)))))

noncomputable def bill33 : Rows := candidate(26624, permute 3 ordered33)
theorem bill33_eq : cross33 = bill33 := by
  rw [done33]
  decide +kernel

theorem pay33 :
    charge 128 cross33 u3 round30 = 167125107959886875636460037634396654130413177189282484658740231009650892131495093168267821089399 ∧
    charge 128 cross33 u3 round31 = 94971125492125288855442500471243851669055779177291084600413064409391005326472398293456403073618 ∧
    charge 128 cross33 u3 round32 = 94948227693415046544586049936970340180466716097107088016975806034396042031624192849440492178824 := by
  rw [bill33_eq]
  decide +kernel

end SquareBand.Input.Plane
