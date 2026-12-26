module

meta import Hubbard.NumWitness
public import Hubbard.Trial.Wing1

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
def centre13 := quartet 32 3 11 L1p3
  (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (initial 2))


noncomputable def stage13ff : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (initial 2)) false))
theorem stage13ff_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (initial 2)) false) stage13ff := by
  unfold singleStage
  decide +kernel

noncomputable def stage13ft : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (initial 2)) true))
theorem stage13ft_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) false) ((openLetters 32 true true raw0 (initial 2)) true) stage13ft := by
  unfold singleStage
  decide +kernel

noncomputable def stage13tf : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (initial 2)) false))
theorem stage13tf_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (initial 2)) false) stage13tf := by
  unfold singleStage
  decide +kernel

noncomputable def stage13tt : Rows := candidate(196608, promote 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (initial 2)) true))
theorem stage13tt_ok :
    singleStage 32 64 11 left1 ((openLetters 32 true true raw0 (initial 2)) true) ((openLetters 32 true true raw0 (initial 2)) true) stage13tt := by
  unfold singleStage
  decide +kernel

def grid13 (a b : Bool) : Rows :=
  if a then (if b then stage13tt else stage13tf)
  else (if b then stage13ft else stage13ff)

theorem assembled13 :
    centre13 = combine 32 64 11 grid13 ∧
    approved 32 3 11 L1p3 (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (initial 2)) = true := by
  unfold centre13
  rw [left1_eq]
  apply fourStages
  intro a b
  cases a <;> cases b
  · exact stage13ff_ok
  · exact stage13ft_ok
  · exact stage13tf_ok
  · exact stage13tt_ok

noncomputable def plane13 : Rows := candidate(786432, combine 32 64 11 grid13)
theorem plane13_eq : centre13 = plane13 := by
  rw [assembled13.1]
  decide +kernel

theorem middle13 :
    Tape true true (leftPart table true 3) (leftHit table true true 3 none)
      rho1 centre13 :=
  last_tape (a := none) tapeL1p3 tag0 tag0 (by decide) (by decide) assembled13.2

def cross13 := contractRow 32 3 centre13 R1p3
theorem crossed13 :
    Accurate 3 cross13 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 3) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle13 tapeR1p3
    (by decide) (by decide) rfl

noncomputable def piece13at0 : Rows := candidate(13312, batch plane13 right1 0 8)
theorem part13at0 : batch plane13 right1 0 8 = piece13at0 := by decide +kernel

noncomputable def piece13at8 : Rows := candidate(13312, batch plane13 right1 8 8)
theorem part13at8 : batch plane13 right1 8 8 = piece13at8 := by decide +kernel

noncomputable def piece13at16 : Rows := candidate(13312, batch plane13 right1 16 8)
theorem part13at16 : batch plane13 right1 16 8 = piece13at16 := by decide +kernel

noncomputable def piece13at24 : Rows := candidate(13312, batch plane13 right1 24 8)
theorem part13at24 : batch plane13 right1 24 8 = piece13at24 := by decide +kernel

noncomputable def piece13at32 : Rows := candidate(13312, batch plane13 right1 32 8)
theorem part13at32 : batch plane13 right1 32 8 = piece13at32 := by decide +kernel

noncomputable def piece13at40 : Rows := candidate(13312, batch plane13 right1 40 8)
theorem part13at40 : batch plane13 right1 40 8 = piece13at40 := by decide +kernel

noncomputable def piece13at48 : Rows := candidate(13312, batch plane13 right1 48 8)
theorem part13at48 : batch plane13 right1 48 8 = piece13at48 := by decide +kernel

noncomputable def piece13at56 : Rows := candidate(13312, batch plane13 right1 56 8)
theorem part13at56 : batch plane13 right1 56 8 = piece13at56 := by decide +kernel

noncomputable def piece13at64 : Rows := candidate(13312, batch plane13 right1 64 8)
theorem part13at64 : batch plane13 right1 64 8 = piece13at64 := by decide +kernel

noncomputable def piece13at72 : Rows := candidate(13312, batch plane13 right1 72 8)
theorem part13at72 : batch plane13 right1 72 8 = piece13at72 := by decide +kernel

noncomputable def piece13at80 : Rows := candidate(13312, batch plane13 right1 80 8)
theorem part13at80 : batch plane13 right1 80 8 = piece13at80 := by decide +kernel

noncomputable def piece13at88 : Rows := candidate(13312, batch plane13 right1 88 8)
theorem part13at88 : batch plane13 right1 88 8 = piece13at88 := by decide +kernel

noncomputable def piece13at96 : Rows := candidate(13312, batch plane13 right1 96 8)
theorem part13at96 : batch plane13 right1 96 8 = piece13at96 := by decide +kernel

noncomputable def piece13at104 : Rows := candidate(13312, batch plane13 right1 104 8)
theorem part13at104 : batch plane13 right1 104 8 = piece13at104 := by decide +kernel

noncomputable def piece13at112 : Rows := candidate(13312, batch plane13 right1 112 8)
theorem part13at112 : batch plane13 right1 112 8 = piece13at112 := by decide +kernel

noncomputable def piece13at120 : Rows := candidate(13312, batch plane13 right1 120 8)
theorem part13at120 : batch plane13 right1 120 8 = piece13at120 := by decide +kernel

noncomputable def piece13at128 : Rows := candidate(13312, batch plane13 right1 128 8)
theorem part13at128 : batch plane13 right1 128 8 = piece13at128 := by decide +kernel

noncomputable def piece13at136 : Rows := candidate(13312, batch plane13 right1 136 8)
theorem part13at136 : batch plane13 right1 136 8 = piece13at136 := by decide +kernel

noncomputable def piece13at144 : Rows := candidate(13312, batch plane13 right1 144 8)
theorem part13at144 : batch plane13 right1 144 8 = piece13at144 := by decide +kernel

noncomputable def piece13at152 : Rows := candidate(13312, batch plane13 right1 152 8)
theorem part13at152 : batch plane13 right1 152 8 = piece13at152 := by decide +kernel

noncomputable def piece13at160 : Rows := candidate(13312, batch plane13 right1 160 8)
theorem part13at160 : batch plane13 right1 160 8 = piece13at160 := by decide +kernel

noncomputable def piece13at168 : Rows := candidate(13312, batch plane13 right1 168 8)
theorem part13at168 : batch plane13 right1 168 8 = piece13at168 := by decide +kernel

noncomputable def piece13at176 : Rows := candidate(13312, batch plane13 right1 176 8)
theorem part13at176 : batch plane13 right1 176 8 = piece13at176 := by decide +kernel

noncomputable def piece13at184 : Rows := candidate(13312, batch plane13 right1 184 8)
theorem part13at184 : batch plane13 right1 184 8 = piece13at184 := by decide +kernel

noncomputable def piece13at192 : Rows := candidate(13312, batch plane13 right1 192 8)
theorem part13at192 : batch plane13 right1 192 8 = piece13at192 := by decide +kernel

noncomputable def piece13at200 : Rows := candidate(13312, batch plane13 right1 200 8)
theorem part13at200 : batch plane13 right1 200 8 = piece13at200 := by decide +kernel

noncomputable def piece13at208 : Rows := candidate(13312, batch plane13 right1 208 8)
theorem part13at208 : batch plane13 right1 208 8 = piece13at208 := by decide +kernel

noncomputable def piece13at216 : Rows := candidate(13312, batch plane13 right1 216 8)
theorem part13at216 : batch plane13 right1 216 8 = piece13at216 := by decide +kernel

noncomputable def piece13at224 : Rows := candidate(13312, batch plane13 right1 224 8)
theorem part13at224 : batch plane13 right1 224 8 = piece13at224 := by decide +kernel

noncomputable def piece13at232 : Rows := candidate(13312, batch plane13 right1 232 8)
theorem part13at232 : batch plane13 right1 232 8 = piece13at232 := by decide +kernel

noncomputable def piece13at240 : Rows := candidate(13312, batch plane13 right1 240 8)
theorem part13at240 : batch plane13 right1 240 8 = piece13at240 := by decide +kernel

noncomputable def piece13at248 : Rows := candidate(13312, batch plane13 right1 248 8)
theorem part13at248 : batch plane13 right1 248 8 = piece13at248 := by decide +kernel

def ordered13 : Rows := (((((piece13at0 ++ piece13at8) ++ (piece13at16 ++ piece13at24)) ++ ((piece13at32 ++ piece13at40) ++ (piece13at48 ++ piece13at56))) ++ (((piece13at64 ++ piece13at72) ++ (piece13at80 ++ piece13at88)) ++ ((piece13at96 ++ piece13at104) ++ (piece13at112 ++ piece13at120)))) ++ ((((piece13at128 ++ piece13at136) ++ (piece13at144 ++ piece13at152)) ++ ((piece13at160 ++ piece13at168) ++ (piece13at176 ++ piece13at184))) ++ (((piece13at192 ++ piece13at200) ++ (piece13at208 ++ piece13at216)) ++ ((piece13at224 ++ piece13at232) ++ (piece13at240 ++ piece13at248)))))

theorem done13 : cross13 = permute 3 ordered13 := by
  unfold cross13
  rw [plane13_eq]
  exact contract_batches right1_eq
    (@batch_join _ _ _ _ 0 128 128
    (@batch_join _ _ _ _ 0 64 64
    (@batch_join _ _ _ _ 0 32 32
    (@batch_join _ _ _ _ 0 16 16
    (@batch_join _ _ _ _ 0 8 8
    part13at0
    part13at8)
    (@batch_join _ _ _ _ 16 8 8
    part13at16
    part13at24))
    (@batch_join _ _ _ _ 32 16 16
    (@batch_join _ _ _ _ 32 8 8
    part13at32
    part13at40)
    (@batch_join _ _ _ _ 48 8 8
    part13at48
    part13at56)))
    (@batch_join _ _ _ _ 64 32 32
    (@batch_join _ _ _ _ 64 16 16
    (@batch_join _ _ _ _ 64 8 8
    part13at64
    part13at72)
    (@batch_join _ _ _ _ 80 8 8
    part13at80
    part13at88))
    (@batch_join _ _ _ _ 96 16 16
    (@batch_join _ _ _ _ 96 8 8
    part13at96
    part13at104)
    (@batch_join _ _ _ _ 112 8 8
    part13at112
    part13at120))))
    (@batch_join _ _ _ _ 128 64 64
    (@batch_join _ _ _ _ 128 32 32
    (@batch_join _ _ _ _ 128 16 16
    (@batch_join _ _ _ _ 128 8 8
    part13at128
    part13at136)
    (@batch_join _ _ _ _ 144 8 8
    part13at144
    part13at152))
    (@batch_join _ _ _ _ 160 16 16
    (@batch_join _ _ _ _ 160 8 8
    part13at160
    part13at168)
    (@batch_join _ _ _ _ 176 8 8
    part13at176
    part13at184)))
    (@batch_join _ _ _ _ 192 32 32
    (@batch_join _ _ _ _ 192 16 16
    (@batch_join _ _ _ _ 192 8 8
    part13at192
    part13at200)
    (@batch_join _ _ _ _ 208 8 8
    part13at208
    part13at216))
    (@batch_join _ _ _ _ 224 16 16
    (@batch_join _ _ _ _ 224 8 8
    part13at224
    part13at232)
    (@batch_join _ _ _ _ 240 8 8
    part13at240
    part13at248)))))

noncomputable def bill13 : Rows := candidate(26624, permute 3 ordered13)
theorem bill13_eq : cross13 = bill13 := by
  rw [done13]
  decide +kernel

theorem pay13 :
    charge 128 cross13 u1 round10 = 167124421140541539200237729153052030811176475825770551859803913396055645596234123995112359148454 ∧
    charge 128 cross13 u1 round11 = 94970909337553683349076840727079037950094530648866430018578819976398513643756280661047787289216 ∧
    charge 128 cross13 u1 round12 = 94948012876361714733911450090432664856222786330023442965407768579532269552449577480862486367395 := by
  rw [bill13_eq]
  decide +kernel

end SquareBand.Input.Plane
