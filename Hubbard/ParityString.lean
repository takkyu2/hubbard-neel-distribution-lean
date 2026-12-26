module

public import Hubbard.RectangleRates
public import Hubbard.LetterEntry

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open Electron Electron.Record Electron.Record.Branch
open scoped ComplexOrder Matrix.Norms.L2Operator
local notation "ω" => spinOrder M
local notation "τ" => order M
variable {Λ : Electron.Lattice M} {r u : ℝ} {F G : Operator M}

def turns : ℕ → ℂ
  | 0 => 1
  | k+1 => (-1)^k * turns k

theorem turns_sq (k : ℕ) : turns k * turns k = 1 := by
  induction k with
  | zero => simp [turns]
  | succ k ih =>
    rw [turns,mul_mul_mul_comm,ih,← mul_pow]
    norm_num

theorem parity_number (σ : Config M) : Electron.parity σ = (-1 : ℂ)^number σ := by
  rw [Electron.parity,wavePhase,number,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => by cases σ i <;> simp

def stringGate (M : Type) [Fintype M] : Op M := Matrix.diagonal (fun σ => turns (number σ))

theorem string_adj : (stringGate M)ᴴ = stringGate M := by
  ext r s
  rw [Matrix.conjTranspose_apply,Complex.star_def]
  by_cases he : r = s
  · subst s
    simp only [stringGate,Matrix.diagonal_apply_eq]
    rcases mul_self_eq_one_iff.mp (turns_sq (number r)) with h|h <;> simp [h]
  simp [stringGate,he,Ne.symm he]

theorem string_sq : stringGate M * stringGate M = 1 := by
  simp only [stringGate,Matrix.diagonal_mul_diagonal,turns_sq,Matrix.diagonal_one]

theorem string_gate : IsGate (stringGate M) := by rw [IsGate,string_adj,string_sq]

theorem string_raise (i : M) :
    act (stringGate M) (c τ i true) = c τ i true * Matrix.diagonal Electron.parity := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  have hd (u : Config M → ℂ) (φ : Wave M) (σ : Config M) :
      (Matrix.diagonal u *ᵥ φ) σ = u σ * φ σ := by
    simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply]
  rw [act,string_adj]
  funext σ
  simp only [stringGate,← Matrix.mulVec_mulVec,hd,c_action,Bool.not_true]
  split
  next h =>
    have hu := update_number σ i
    rw [← h,Function.update_eq_self] at hu
    rw [hu,turns,parity_number]
    let k := number (Function.update σ i false)
    linear_combination (-1:ℂ)^k * wavePhase (before τ i) σ * ψ (Function.update σ i false) *
      turns_sq k
  exact mul_zero _

theorem parity_adj :
    (Matrix.diagonal Electron.parity : Op M)ᴴ = Matrix.diagonal Electron.parity :=
  (show Signs (fun _ : M => -1) by intro;norm_num).D_adj

theorem string_lower (i : M) :
    act (stringGate M) (c τ i false) = Matrix.diagonal Electron.parity * c τ i false := by
  simpa only [← act_adj,Matrix.conjTranspose_mul,c_adj,parity_adj,Bool.not_true] using
    congrArg Matrix.conjTranspose (string_raise i)

theorem string_E (i j : M) : act (stringGate M) (E i j) = E i j := by
  rw [E,string_gate.act_mul,string_raise,string_lower,mul_assoc,
    ← mul_assoc (Matrix.diagonal _),Matrix.diagonal_mul_diagonal]
  simp only [Electron.parity_sq,Matrix.diagonal_one,one_mul]

def destring (M : Type) [Fintype M] := twoLeg (stringGate M) 1

theorem destring_adj : (destring M)ᴴ = destring M := by
  have hh (A B : Op M) : (twoLeg A B)ᴴ = twoLeg Aᴴ Bᴴ := by
    ext i j
    simp [twoLeg]
  rw [destring,hh,string_adj,Matrix.conjTranspose_one]

theorem destring_gate : IsGate (destring M) := by
  rw [IsGate,destring_adj,destring,← twoLeg_mul,string_sq,one_mul,twoLeg_self,cp_one]

theorem destring_pair (A B : Op M) :
    act (destring M) (twoLeg A B) = twoLeg (act (stringGate M) A) B := by
  rw [act,destring_adj,destring,← twoLeg_mul,← twoLeg_mul,one_mul,mul_one,act,string_adj]

theorem destring_delta (i : M) :
    act (destring M) (cp (c τ i false)) = Delta ω i := by
  rw [← twoLeg_self,destring_pair,string_lower,Delta,destroy,destroy,
    ← leg_down,← leg_up,← twoLeg_mul,mul_one]

theorem destring_delta_adj (i : M) :
    act (destring M) (cp (c τ i true)) = (Delta ω i)ᴴ := by
  rw [← destring_delta,← act_adj,cp_adj,c_adj]
  rfl

end Transverse
end Hubbard
