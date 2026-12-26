module

public import Hubbard.RecordPrices

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange
namespace IMS
variable {X : Type} [Fintype X] {G : Lattice X} {o : Ordering X}
    {i j k : X} {Y : Finset X} {A B : Operator X} {t u e : ℝ}
    {p q : Config X} {f g : Config X → ℝ} {ι : Type} [Fintype ι]

namespace Frame
variable (D : Frame o) (v : Ket X)

variable {F : Config X → Config X → ℝ} {C b : ℝ}
    {w : X → Config X → ℝ}

def coverage (w : X → Config X → ℝ) := ∑ i, mass (D.wave v (w i))

def loss (w : X → Config X → ℝ) := ∑ i, (ev (D.wave v (w i)) (bad i)).re

theorem coverage_nonneg (w : X → Config X → ℝ) : 0 ≤ D.coverage v w :=
  Finset.sum_nonneg fun _ _ => mass_nonneg _

theorem loss_nonneg (w : X → Config X → ℝ) : 0 ≤ D.loss v w :=
  Finset.sum_nonneg fun i _ => proj_nn _ (bad_adj i) (bad_sq i)

def Fits (G : Lattice X) (F : Config X → Config X → ℝ) (C : ℝ) (w : X → Config X → ℝ) :=
  ∀ i a p q, Step i (G.next i a) p q → |F p q| ≤ C*w i p*w i q

theorem dissipation (hu : 0 < u) (t e : ℝ) (h₀ : ∀ p, F p p = 0) (hf : Fits G F C w) :
    -(D.pair v (Current.shifted G o t u e) F)/2 ≤
      u/16 * D.loss v w + 4096*C^2*(t^2/u) * D.coverage v w := by
  rw [D.pair_shifted v G t u e h₀,neg_neg,div_le_iff₀ (by norm_num : (0:ℝ)<2),
    Finset.mul_sum,Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
    D.pair_price v hu t (G.ne i a) (hf i a)).trans_eq ?_
  simp only [Fintype.sum_bool,Finset.sum_add_distrib,← Finset.mul_sum,loss,coverage,mul_add]
  ring

end Frame

end IMS
end Hubbard.Electron
