module

public import Hubbard.Ray
public import Hubbard.TiltedFlags

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)
    {i j k : X} {p : ProbabilityMeasure Axis} {A : Operator X}

open IMS IMS.Frame
variable {ι : Type} [Fintype ι] {l : ι → Space X → ℝ} {s : Space X → ℝ}
    {Y : ι → Finset X} {a : ι → ℝ} {B H₀ b : ℝ} {S : Finset X}

@[fun_prop] theorem flag_cont (b : Bool) : Continuous (fun x : ℝ => flag x b) := by
  have ho (c : Bool) : Continuous (fun x : ℝ => odds x c) := by
    cases c <;> simp [odds] <;> fun_prop
  exact (ho b).div (by unfold Frame.length;fun_prop) (fun x => (odds_pos x).ne')

@[fun_prop] theorem probability_cont : Continuous probability :=
  (flag_cont true).pow 2

def choiceWeight (l : ι → Space X → ℝ) (σ : Config ι) (r : Space X) :=
  Coin.root (fun j => flag (l j r)) σ

def rayWeight (s : Space X → ℝ) (l : ι → Space X → ℝ) (σ : Config ι) (r : Space X) :=
  choiceWeight l σ r * Real.exp (s r/2)

def fee (Y : ι → Finset X) (a : ι → ℝ) (l : ι → Space X → ℝ) (r : Space X) :=
  ∑ j, (Y j).card * a j^2 * probability (l j r)

omit [Fintype X] in
@[fun_prop] theorem choice_cont (hl : ∀ j, Continuous (l j)) (σ : Config ι) :
    Continuous (choiceWeight l σ) := by
  unfold choiceWeight Coin.root
  exact continuous_finsetProd _ fun j _ => (flag_cont _).comp (hl j)

omit [Fintype X] in
@[fun_prop] theorem rayWeight_cont (hs : Continuous s) (hl : ∀ j, Continuous (l j)) (σ : Config ι) :
    Continuous (rayWeight s l σ) :=
  (choice_cont hl σ).mul ((hs.div_const 2).rexp)

omit [Fintype X] in
@[fun_prop] theorem fee_cont (Y : ι → Finset X) (a : ι → ℝ) (hl : ∀ j, Continuous (l j)) :
    Continuous (fee Y a l) := by
  unfold fee;fun_prop

omit [Fintype X] [Fintype ι] in
theorem stochastic (l : ι → Space X → ℝ) (r : Space X) :
    Coin.Stochastic (fun j => flag (l j r)) :=
  ⟨fun _ _ => flag_nn ..,fun _ => flag_sq _⟩

omit [Fintype X] in
theorem choice_total (l : ι → Space X → ℝ) (r : Space X) :
    ∑ σ, choiceWeight l σ r ^ 2 = 1 :=
  Coin.total (stochastic l r)

omit [Fintype X] in
theorem choice_marginal (l : ι → Space X → ℝ) (r : Space X) (j : ι) :
    ∑ σ, (if σ j then choiceWeight l σ r ^ 2 else 0) = probability (l j r) :=
  Coin.marginal (stochastic l r) j

omit [Fintype X] in
theorem choice_dist {r r' : Space X} (hl : ∀ j, |l j r-l j r'| ≤ 1) :
    (∑ σ, (choiceWeight l σ r-choiceWeight l σ r')^2) ≤
      ∑ j, 4*(l j r-l j r')^2*probability (l j r) :=
  (Coin.distance (stochastic l r) (stochastic l r')).trans (Finset.sum_le_sum fun j _ =>
    flag_bound (hl j))

omit [Fintype X] in
theorem rayWeight_sq (s : Space X → ℝ) (l : ι → Space X → ℝ) (σ : Config ι) (r : Space X) :
    rayWeight s l σ r ^ 2 = choiceWeight l σ r ^ 2 * Real.exp (s r) := by
  rw [rayWeight,mul_pow,← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(s r/2) = s r by push_cast;ring]

omit [Fintype X] in
theorem rayWeight_total (s : Space X → ℝ) (l : ι → Space X → ℝ) (r : Space X) :
    ∑ σ, rayWeight s l σ r ^ 2 = Real.exp (s r) := by
  simp only [rayWeight_sq,← Finset.sum_mul,choice_total,one_mul]

end Readout
end Hubbard.Electron
