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
def centre03 := quartet 32 3 11 L0p3
  (openLetters 32 true false raw0 (initial 2)) (openLetters 32 true false raw0 (initial 2))


noncomputable def stage03ff : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (initial 2)) false))
theorem stage03ff_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (initial 2)) false) stage03ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage03ft : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (initial 2)) true))
theorem stage03ft_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) false) ((openLetters 32 true false raw0 (initial 2)) true) stage03ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage03tf : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (initial 2)) false))
theorem stage03tf_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (initial 2)) false) stage03tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage03tt : Rows := candidate(196608, promote 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (initial 2)) true))
theorem stage03tt_ok :
    singleStage 32 64 11 left0 ((openLetters 32 true false raw0 (initial 2)) true) ((openLetters 32 true false raw0 (initial 2)) true) stage03tt := by
  unfold singleStage
  decide +kernel

def grid03 (a b : Bool) : Rows :=
  if a then (if b then stage03tt else stage03tf)
  else (if b then stage03ft else stage03ff)

theorem assembled03 :
    centre03 = combine 32 64 11 grid03 ∧
    approved 32 3 11 L0p3 (openLetters 32 true false raw0 (initial 2)) (openLetters 32 true false raw0 (initial 2)) = true := by
  unfold centre03
  rw [left0_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage03ff_ok
  · exact stage03ft_ok
  · exact stage03tf_ok
  · exact stage03tt_ok

noncomputable def plane03 : Rows := candidate(786432, combine 32 64 11 grid03)
theorem plane03_eq : centre03 = plane03 := by
  rw [assembled03.1]
  decide +kernel

theorem middle03 :
    Tape true false (leftPart table true 3) (leftHit table true false 3 none)
      rho1 centre03 :=
  last_tape (a := none) tapeL0p3 tag0 tag0 (by decide) (by decide) assembled03.2

def cross03 := contractRow 32 3 centre03 R0p3
theorem crossed03 :
    Accurate 3 cross03 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 3) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle03 tapeR0p3
    (by decide) (by decide) rfl

noncomputable def piece03at0 : Rows := candidate(13312, batch plane03 right0 0 8)
theorem part03at0 : batch plane03 right0 0 8 = piece03at0 := by decide +kernel

noncomputable def piece03at8 : Rows := candidate(13312, batch plane03 right0 8 8)
theorem part03at8 : batch plane03 right0 8 8 = piece03at8 := by decide +kernel

noncomputable def piece03at16 : Rows := candidate(13312, batch plane03 right0 16 8)
theorem part03at16 : batch plane03 right0 16 8 = piece03at16 := by decide +kernel

noncomputable def piece03at24 : Rows := candidate(13312, batch plane03 right0 24 8)
theorem part03at24 : batch plane03 right0 24 8 = piece03at24 := by decide +kernel

noncomputable def piece03at32 : Rows := candidate(13312, batch plane03 right0 32 8)
theorem part03at32 : batch plane03 right0 32 8 = piece03at32 := by decide +kernel

noncomputable def piece03at40 : Rows := candidate(13312, batch plane03 right0 40 8)
theorem part03at40 : batch plane03 right0 40 8 = piece03at40 := by decide +kernel

noncomputable def piece03at48 : Rows := candidate(13312, batch plane03 right0 48 8)
theorem part03at48 : batch plane03 right0 48 8 = piece03at48 := by decide +kernel

noncomputable def piece03at56 : Rows := candidate(13312, batch plane03 right0 56 8)
theorem part03at56 : batch plane03 right0 56 8 = piece03at56 := by decide +kernel

noncomputable def piece03at64 : Rows := candidate(13312, batch plane03 right0 64 8)
theorem part03at64 : batch plane03 right0 64 8 = piece03at64 := by decide +kernel

noncomputable def piece03at72 : Rows := candidate(13312, batch plane03 right0 72 8)
theorem part03at72 : batch plane03 right0 72 8 = piece03at72 := by decide +kernel

noncomputable def piece03at80 : Rows := candidate(13312, batch plane03 right0 80 8)
theorem part03at80 : batch plane03 right0 80 8 = piece03at80 := by decide +kernel

noncomputable def piece03at88 : Rows := candidate(13312, batch plane03 right0 88 8)
theorem part03at88 : batch plane03 right0 88 8 = piece03at88 := by decide +kernel

noncomputable def piece03at96 : Rows := candidate(13312, batch plane03 right0 96 8)
theorem part03at96 : batch plane03 right0 96 8 = piece03at96 := by decide +kernel

noncomputable def piece03at104 : Rows := candidate(13312, batch plane03 right0 104 8)
theorem part03at104 : batch plane03 right0 104 8 = piece03at104 := by decide +kernel

noncomputable def piece03at112 : Rows := candidate(13312, batch plane03 right0 112 8)
theorem part03at112 : batch plane03 right0 112 8 = piece03at112 := by decide +kernel

noncomputable def piece03at120 : Rows := candidate(13312, batch plane03 right0 120 8)
theorem part03at120 : batch plane03 right0 120 8 = piece03at120 := by decide +kernel

noncomputable def piece03at128 : Rows := candidate(13312, batch plane03 right0 128 8)
theorem part03at128 : batch plane03 right0 128 8 = piece03at128 := by decide +kernel

noncomputable def piece03at136 : Rows := candidate(13312, batch plane03 right0 136 8)
theorem part03at136 : batch plane03 right0 136 8 = piece03at136 := by decide +kernel

noncomputable def piece03at144 : Rows := candidate(13312, batch plane03 right0 144 8)
theorem part03at144 : batch plane03 right0 144 8 = piece03at144 := by decide +kernel

noncomputable def piece03at152 : Rows := candidate(13312, batch plane03 right0 152 8)
theorem part03at152 : batch plane03 right0 152 8 = piece03at152 := by decide +kernel

noncomputable def piece03at160 : Rows := candidate(13312, batch plane03 right0 160 8)
theorem part03at160 : batch plane03 right0 160 8 = piece03at160 := by decide +kernel

noncomputable def piece03at168 : Rows := candidate(13312, batch plane03 right0 168 8)
theorem part03at168 : batch plane03 right0 168 8 = piece03at168 := by decide +kernel

noncomputable def piece03at176 : Rows := candidate(13312, batch plane03 right0 176 8)
theorem part03at176 : batch plane03 right0 176 8 = piece03at176 := by decide +kernel

noncomputable def piece03at184 : Rows := candidate(13312, batch plane03 right0 184 8)
theorem part03at184 : batch plane03 right0 184 8 = piece03at184 := by decide +kernel

noncomputable def piece03at192 : Rows := candidate(13312, batch plane03 right0 192 8)
theorem part03at192 : batch plane03 right0 192 8 = piece03at192 := by decide +kernel

noncomputable def piece03at200 : Rows := candidate(13312, batch plane03 right0 200 8)
theorem part03at200 : batch plane03 right0 200 8 = piece03at200 := by decide +kernel

noncomputable def piece03at208 : Rows := candidate(13312, batch plane03 right0 208 8)
theorem part03at208 : batch plane03 right0 208 8 = piece03at208 := by decide +kernel

noncomputable def piece03at216 : Rows := candidate(13312, batch plane03 right0 216 8)
theorem part03at216 : batch plane03 right0 216 8 = piece03at216 := by decide +kernel

noncomputable def piece03at224 : Rows := candidate(13312, batch plane03 right0 224 8)
theorem part03at224 : batch plane03 right0 224 8 = piece03at224 := by decide +kernel

noncomputable def piece03at232 : Rows := candidate(13312, batch plane03 right0 232 8)
theorem part03at232 : batch plane03 right0 232 8 = piece03at232 := by decide +kernel

noncomputable def piece03at240 : Rows := candidate(13312, batch plane03 right0 240 8)
theorem part03at240 : batch plane03 right0 240 8 = piece03at240 := by decide +kernel

noncomputable def piece03at248 : Rows := candidate(13312, batch plane03 right0 248 8)
theorem part03at248 : batch plane03 right0 248 8 = piece03at248 := by decide +kernel

def ordered03 : Rows := (((((piece03at0 ++ piece03at8) ++ (piece03at16 ++ piece03at24)) ++ ((piece03at32 ++ piece03at40) ++ (piece03at48 ++ piece03at56))) ++ (((piece03at64 ++ piece03at72) ++ (piece03at80 ++ piece03at88)) ++ ((piece03at96 ++ piece03at104) ++ (piece03at112 ++ piece03at120)))) ++ ((((piece03at128 ++ piece03at136) ++ (piece03at144 ++ piece03at152)) ++ ((piece03at160 ++ piece03at168) ++ (piece03at176 ++ piece03at184))) ++ (((piece03at192 ++ piece03at200) ++ (piece03at208 ++ piece03at216)) ++ ((piece03at224 ++ piece03at232) ++ (piece03at240 ++ piece03at248)))))

theorem done03 : cross03 = permute 3 ordered03 := by
  unfold cross03
  rw [plane03_eq]
  exact contract_batches right0_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part03at0
    part03at8)
    (@batch_join _ _ _ _ 16 8 8
    part03at16
    part03at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part03at32
    part03at40)
    (@batch_join _ _ _ _ 48 8 8
    part03at48
    part03at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part03at64
    part03at72)
    (@batch_join _ _ _ _ 80 8 8
    part03at80
    part03at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part03at96
    part03at104)
    (@batch_join _ _ _ _ 112 8 8
    part03at112
    part03at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part03at128
    part03at136)
    (@batch_join _ _ _ _ 144 8 8
    part03at144
    part03at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part03at160
    part03at168)
    (@batch_join _ _ _ _ 176 8 8
    part03at176
    part03at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part03at192
    part03at200)
    (@batch_join _ _ _ _ 208 8 8
    part03at208
    part03at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part03at224
    part03at232)
    (@batch_join _ _ _ _ 240 8 8
    part03at240
    part03at248)))))

noncomputable def bill03 : Rows := candidate(26624, permute 3 ordered03)
theorem bill03_eq : cross03 = bill03 := by
  rw [done03]
  decide +kernel

theorem pay03 :
    charge 128 cross03 u0 round00 = 167105888765502717220463064614236114652153197977708327878801525175420623981118271027444033067406 ∧
    charge 128 cross03 u0 round01 = 94890472110947614297992622971883189145086228226638456203233592164134992488878294523691240073824 ∧
    charge 128 cross03 u0 round02 = 94867519169446921850811260922275881689845589925920347088637399490135947914657083196996265998386 := by
  rw [bill03_eq]
  decide +kernel

end SquareBand.Input.Plane
