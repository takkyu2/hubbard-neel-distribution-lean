module

public import Hubbard.BernoulliProduct
public import Hubbard.RecordDissipation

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

variable {σ : ι → Config X → ℝ} {w : X → Config X → ℝ} {C : ℝ}

def pick (q : Config X) : Finset X := Finset.univ.filter fun i => q i

def trial (w : X → Config X → ℝ) (q p : Config X) : ℝ :=
  Coin.factors (fun i => w i p) q

theorem trial_sum (h : ∀ i p, Coin.Valid (w i p)) (p : Config X) :
    ∑ q, trial w q p ^ 2 = 1 := Coin.normalized fun i => h i p

theorem trial_single (h : ∀ i p, Coin.Valid (w i p)) (p : Config X) (i : X) :
    ∑ q : Config X, (if q i then trial w q p^2 else 0) = (w i p)^2 :=
  Coin.select (fun i => h i p) i

theorem trial_cost (h : ∀ i p, Coin.Valid (w i p)) (p q : Config X) :
    ∑ a, jump (trial w a) p q ≤ 2 * ∑ i, jump (w i) p q :=
  Coin.cost (fun i => h i p) (fun i => h i q)

theorem trial_average (h : ∀ i p, Coin.Valid (w i p)) (i : X) (f : Config X → ℝ) :
    ∑ q, (if i ∈ pick q then (∑ p, trial w q p ^ 2 * f p) else 0) =
      ∑ p, (w i p)^2 * f p := by
  simp only [pick,Finset.mem_filter,Finset.mem_univ,true_and]
  have he (p) := trial_single h p i
  conv_rhs => simp only [← he,Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun q _ => ?_
  cases q i <;> simp

theorem trial_coverage (h : ∀ i p, Coin.Valid (w i p)) :
    ∑ q, ((pick q).card:ℝ) * mass (D.wave v (trial w q)) = D.coverage v w := by
  have hc (q : Config X) : ((pick q).card:ℝ) * mass (D.wave v (trial w q)) =
      ∑ i, if i ∈ pick q then mass (D.wave v (trial w q)) else 0 := by
    simp only [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  simp only [hc,coverage]
  simp only [D.mass_wave]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => trial_average h i (fun p => D.amplitude v p^2)

theorem trial_loss (h : ∀ i p, Coin.Valid (w i p)) :
    ∑ q, ∑ i ∈ pick q, (ev (D.wave v (trial w q)) (bad i)).re = D.loss v w := by
  have hs (q : Config X) (f : X → ℝ) :
      ∑ i ∈ pick q, f i = ∑ i, if i ∈ pick q then f i else 0 := by
    rw [Finset.sum_ite_mem,Finset.univ_inter]
  simp only [hs,loss,D.bad_wave]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => trial_average h i (fun p => D.portion v i p^2)

end Frame

end IMS
end Hubbard.Electron
