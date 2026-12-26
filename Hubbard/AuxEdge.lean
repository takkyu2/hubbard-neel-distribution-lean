module

public import Hubbard.BoxLocal
public import Hubbard.LocalCAR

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

local notation "T₀" => transfer ω
local notation "A₀" => gen ω
local notation "C₀" => excite ω
local notation "E₀" => effective ω Γ
variable {A : Site L → Site L → Operator (Site L)}

open Electron.Record
local notation "P₊" => liftPlus Γ ω
local notation "Q₊" => fun i : Y => n ω i true
variable {i j k : Site L}

def auxX (i : Y) := ((squareBox he).sign i:ℂ) • (P₊ i + (P₊ i)ᴴ)
def auxZ (L : ℕ) (i : Site L) := (2:ℂ) • n (spinOrder (Site L)) i true - 1

theorem up_good (i : Y) :
    P₊ i * good i = plus ω i ∧ (P₊ i)ᴴ * good i = minus ω i := by
  constructor
  · rw [liftPlus,add_mul,Matrix.smul_mul,adj_delta_kill,smul_zero,add_zero]
    exact (turn_on ω i true).2
  rw [liftPlus,Matrix.conjTranspose_add,adj_plus,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose,add_mul,Matrix.smul_mul,Delta,delta_kill,smul_zero,add_zero]
  exact (turn_on ω i false).2

theorem auxX_good (i : Y) : auxX he i * good i = Xsite Γ i := by
  rw [auxX,Matrix.smul_mul,add_mul,(up_good he i).1,(up_good he i).2,Xeq]

theorem auxX_adj (i : Y) : (auxX he i)ᴴ = auxX he i := by
  simp only [auxX,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,add_comm]

theorem up_support (i : Y) (b : Bool) :
    Support.In ω {i} (liftLetter Γ ω i b) := by
  have h : i ∈ ({i} : Finset Y) := Finset.mem_singleton_self _
  have hd : Branch.Near ω {i} (Delta ω i) := by
    intro B hb
    exact (hb i h false false).mul_right (hb i h true false)
  have hu : Branch.Near ω {i} (P₊ i) := by
    intro B hb
    exact (hb.bil h h true false).add_right ((hd.adjoint _ hb).smul_right _)
  cases b
  · exact hu.adjoint.local_support
  exact hu.local_support

theorem up_bad (i j : Y) (b : Bool) : Commute (bad j) (liftLetter Γ ω i b) := by
  by_cases h : j=i
  · subst j
    have hl : good i * P₊ i = plus ω i := by
      have hr := congrArg Matrix.conjTranspose (up_good he i).2
      simpa only [Matrix.conjTranspose_mul,good_adj,Matrix.conjTranspose_conjTranspose,
        ← adj_plus] using hr
    have ht : Commute (good i) (P₊ i) := hl.trans (up_good he i).1.symm
    have hu : Commute (bad i) (P₊ i) := by
      simpa [good,Commute,SemiconjBy] using (Commute.one_left (P₊ i)).sub_left ht
    cases b
    · have hh := congrArg Matrix.conjTranspose hu.eq
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,bad_adj] at hh
      exact hh.symm
    exact hu
  exact away_local (up_support he i b) (by simpa using h)

theorem up_comm (h : i ≠ j) (s b : Bool) :
    Commute (liftLetter Γ ω i s) (liftLetter Γ ω j b) := by
  obtain ⟨V,hV⟩ := decode Γ ω
  have hd := congrArg (act V) (ladder_commute ((up Y).injective.ne h) s b)
  rw [hV.unit.act_mul,hV.unit.act_mul,hV.letters,hV.letters] at hd
  exact hd

theorem up_sq (i : Y) (b : Bool) :
    liftLetter Γ ω i b * liftLetter Γ ω i b = 0 := by
  obtain ⟨V,hV⟩ := decode Γ ω
  rw [← hV.letters,← hV.unit.act_mul,ladder_nilpotent]
  simp [act]

theorem up_anti (i : Y) :
    (P₊ i)ᴴ * P₊ i + P₊ i * (P₊ i)ᴴ = 1 := by
  obtain ⟨V,hV⟩ := decode Γ ω
  have h := congrArg (act V) (anti_commute (up Y i))
  rw [act_add,XY.hop,hV.unit.act_mul,hV.unit.act_mul,hV.letters,hV.letters,
    show act V 1 = 1 from by rw [act,mul_one];exact hV.unit] at h
  exact h

local notation "η" => Electron.Lattice.sign Γ

theorem aux_up (i : Y) : auxX he i * P₊ i + P₊ i * auxX he i = (η i:ℂ) • 1 := by
  have h : P₊ i * P₊ i = 0 := up_sq he i true
  rw [auxX,Matrix.smul_mul,Matrix.mul_smul,← smul_add,add_mul,mul_add,h,zero_add,zero_add,
    up_anti]

theorem aux_down (i : Y) : auxX he i * (P₊ i)ᴴ + (P₊ i)ᴴ * auxX he i = (η i:ℂ) • 1 := by
  have h : (P₊ i)ᴴ * (P₊ i)ᴴ = 0 := up_sq he i false
  rw [auxX,Matrix.smul_mul,Matrix.mul_smul,← smul_add,add_mul,mul_add,h,add_zero,add_zero,
    add_comm,up_anti]

theorem aux_count (i : Y) :
    auxX he i * n ω i true + n ω i true * auxX he i = auxX he i := by
  have h₁ : P₊ i * P₊ i = 0 := up_sq he i true
  have h₂ : (P₊ i)ᴴ * (P₊ i)ᴴ = 0 := up_sq he i false
  have hz : P₊ i * (auxX he i * (P₊ i)ᴴ) = 0 := by
    rw [auxX,Matrix.smul_mul,add_mul,h₂,add_zero,Matrix.mul_smul,← mul_assoc,h₁,
      zero_mul,smul_zero]
  have hu := eq_sub_of_add_eq (aux_up he i)
  have hd := eq_sub_of_add_eq ((add_comm _ _).trans (aux_down he i))
  rw [← lift_occ Γ,← mul_assoc,hu,sub_mul,mul_assoc,mul_assoc (P₊ i) _ (auxX he i),
    hd,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,hz,sub_zero,sub_zero,
    ← smul_add,add_comm ((P₊ i)ᴴ)]
  rfl

theorem aux_far (h : i ≠ j) (b : Bool) : Commute (auxX he i) (liftLetter Γ ω j b) :=
  ((up_comm he h true b).add_left (up_comm he h false b)).smul_left _

theorem aux_square (i : Y) : auxX he i * auxX he i = 1 := by
  have h₁ : P₊ i * P₊ i = 0 := up_sq he i true
  have h₂ : (P₊ i)ᴴ * (P₊ i)ᴴ = 0 := up_sq he i false
  rw [auxX,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,
    (squareBox he).unit,Complex.ofReal_one,one_smul,mul_add,add_mul,add_mul,h₁,h₂,zero_add,
    add_zero,up_anti]

theorem norm_aux (i : Y) : ‖auxX he i‖ = 1 :=
  Bound.gate (by rw [IsGate,auxX_adj,aux_square])

theorem auxZ_good (i : Y) : auxZ L i * good i = Zsite i := by
  rw [auxZ,sub_mul,one_mul,Matrix.smul_mul]
  have hx : Zsite i = n ω i true - n ω i false := rfl
  rw [hx]
  apply Matrix.ext_iff_mulVec.mpr
  intro φ
  funext σ
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,n_eq,number_action,good_action]
  cases a : σ (i,true) <;> cases b : σ (i,false) <;> simp [defect,a,b]
  ring

theorem aux_diagonal (hi : i ≠ j) :
    auxX he j * Exchange.diagonal ω i j + Exchange.diagonal ω i j * auxX he j =
      auxX he j := by
  have h : Commute (auxX he j) (n ω i true) := by
    rw [← lift_occ Γ]
    exact (aux_far he hi.symm true).mul_right (aux_far he hi.symm false)
  have hh := aux_count he j
  have hl := congrArg (n ω i true * ·) hh
  have hr := congrArg (· * n ω i true) hh
  rw [mul_add,← mul_assoc,← h.eq] at hl
  rw [add_mul,mul_assoc (n ω j true),h.eq] at hr
  rw [Exchange.diagonal]
  linear_combination (norm := noncomm_ring) hh - hl - hr

theorem aux_flip (hi : i ≠ j) :
    auxX he j * (flipHop ω Γ i j + flipHop ω Γ j i) +
      (flipHop ω Γ i j + flipHop ω Γ j i) * auxX he j =
      (η j:ℂ) • (P₊ i + (P₊ i)ᴴ) := by
  have h₁ : Commute (auxX he j) (P₊ i) := aux_far he hi.symm true
  have h₂ : Commute (auxX he j) (P₊ i)ᴴ := aux_far he hi.symm false
  rw [mul_add,add_mul,add_add_add_comm,flipHop,flipHop,← mul_assoc,h₁.eq,mul_assoc,
    mul_assoc (P₊ i) _ (auxX he j),← mul_add,aux_down,Matrix.mul_smul,mul_one,
    mul_assoc (P₊ j),← h₂.eq,← mul_assoc (P₊ j),← mul_assoc,← add_mul,aux_up,
    Matrix.smul_mul,one_mul,smul_add]

theorem boundary_anti (hi : i ≠ j) (hs : η j = -η i) :
    auxX he j * E₀ i j + E₀ i j * auxX he j = auxX he j + auxX he i := by
  rw [effective,mul_sub,sub_mul,sub_add_sub_comm,aux_diagonal he hi,aux_flip he hi,hs,
    Complex.ofReal_neg,neg_smul,sub_neg_eq_add]
  rfl

end LocalTurn
end Hubbard
