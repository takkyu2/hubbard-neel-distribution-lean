module

public import Hubbard.JointBath

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Charge Electron.Exchange Transverse
namespace LocalTurn
variable {L : ℕ} (he : Even (L+3))
local notation "Γ" => squareBox he
local notation "Y" => Site L
local notation "ω" => spinOrder Y
variable {ψ : Ket (Site L)} {p r : ℝ} {C S : Finset (Bond L)}

variable {X : Type} [Fintype X] {f : X ↪ Site L} {V : Operator (Site L)}

def fieldZ (x : X) : Op X := (2:ℂ) • XY.hop x x - 1

def endX (s : ℝ) (x : X) : Op X := 1 + (s:ℂ) • (ladder x true + ladder x false)

def exchange2 (x y : X) : Op X :=
  (2:ℂ) • (XY.hop x x + XY.hop y y - XY.hop x x * XY.hop y y - XY.hop y y * XY.hop x x -
    (XY.hop x y + XY.hop y x))

theorem fieldZ_adj (x : X) : (fieldZ x)ᴴ = fieldZ x := by
  simp only [fieldZ,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
    Complex.star_def,map_ofNat,hop_adj,Matrix.conjTranspose_one]

theorem endX_adj (s : ℝ) (x : X) : (endX s x)ᴴ = endX s x := by
  simp only [endX,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,ladder_adj,Matrix.conjTranspose_one,Bool.not_true,
    Bool.not_false,add_comm]

theorem exchange2_adj (x y : X) : (exchange2 x y)ᴴ = exchange2 x y := by
  simp only [exchange2,Matrix.conjTranspose_smul,Complex.star_def,map_ofNat,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_add,Matrix.conjTranspose_mul,hop_adj]
  rw [add_comm (XY.hop y x),sub_right_comm _ (_ * _) (_ * _)]

theorem hop_count (x y : X) : Commute (XY.hop x x) (XY.hop y y) := by
  by_cases h : x=y
  · subst y;exact Commute.refl _
  have hc (a b : Bool) : Commute (ladder x a) (ladder y b) := ladder_commute h a b
  exact ((hc true true).mul_right (hc true false)).mul_left
    ((hc false true).mul_right (hc false false))

theorem fieldZ_spin (x : X) : fieldZ x = (2:ℂ) • XY.Square.spinZ x := by
  rw [fieldZ,XY.Square.spinZ,smul_sub,smul_smul]
  norm_num

theorem exchange2_spin (x y : X) :
    exchange2 x y = 1 - (4:ℂ) • Torus.exchange x y := by
  rw [exchange2,Torus.exchange,XY.Square.spinZ,XY.Square.spinZ,hop_adj,sub_mul,mul_sub,
    (hop_count y x).eq,Matrix.smul_mul,one_mul,Matrix.mul_smul,mul_one]
  push_cast
  module

theorem play_hop (hV : Decode Γ ω V) (f : X ↪ Y) (x y : X) :
    play (innerMap f) V (XY.hop x y) = flipHop ω Γ (f x) (f y) := by
  rw [XY.hop,play_mul _ hV.unit,play_ladder,play_ladder,innerMap,
    Function.Embedding.trans_apply,Function.Embedding.trans_apply,hV.letters,hV.letters]
  rfl

theorem play_count (hV : Decode Γ ω V) (f : X ↪ Y) (x : X) :
    play (innerMap f) V (XY.hop x x) = n ω (f x) true := by
  rw [play_hop he hV,flipHop,lift_occ]

theorem play_field (hV : Decode Γ ω V) (f : X ↪ Y) (x : X) :
    play (innerMap f) V (fieldZ x) = auxZ L (f x) := by
  have hc := play_count he hV f x
  unfold play at *
  rw [fieldZ,extend_sub,extend_smul,extend_one,act_sub,act_smul,hV.unit.one,hc]
  rfl

theorem play_end (hV : Decode Γ ω V) (f : X ↪ Y) (x : X) :
    play (innerMap f) V (endX ((squareBox he).sign (f x)) x) = 1 + auxX he (f x) := by
  have hl (b : Bool) : act V (extendOp (innerMap f) (ladder x b)) = liftLetter Γ ω (f x) b :=
    (play_ladder (innerMap f) V x b).trans (hV.letters (f x) b)
  rw [play,endX,extend_add,extend_one,extend_smul,extend_add,act_add,hV.unit.one,act_smul,
    act_add,hl,hl]
  rfl

theorem play_exchange (hV : Decode Γ ω V) (f : X ↪ Y) (x y : X) :
    play (innerMap f) V (exchange2 x y) = (2:ℂ) • effective ω Γ (f x) (f y) := by
  have hp (i j : X) := play_hop he hV f i j
  have hc (i : X) := play_count he hV f i
  unfold play at *
  simp only [exchange2,extend_smul,extend_sub,extend_add,extend_mul,act_smul,act_sub,
    act_add,hV.unit.act_mul,hc,hp]
  rfl

end LocalTurn
end Hubbard
