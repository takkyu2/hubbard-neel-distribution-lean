module

public import Hubbard.Initialization

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Readout Electron.Exchange Record Rotations LocalTurn
namespace Signal
variable {L : ℕ} {he : Even (L+3)} {p : ProbabilityMeasure Axis}
    {a : Mixed.V3} {g : Site L → ℝ}
    {m d b t u c : ℝ} {φ ψ : Ket (Site L)}
local notation "Y" => Site L
local notation "ω" => spinOrder (Site L)
open LocalTurn.Patch
variable {ι κ : Type} {T B j : ℕ} {F : Finset ι} {x : ι → Site L}
  {U : Finset κ} {z : κ → Site L} {τ : ℝ} {H : κ → Site L → ℝ}
variable {n e S : ℕ} {l : κ → Site L}
open Tile
variable {μ : Measure (Space (Site L))} [IsProbabilityMeasure μ]
  {i k : ℕ}
variable {N : ℕ} {hN : N+3 ≤ L+3} {r : Space (Site L)}
open Seed
variable {v w η : ℝ}
variable {M ε : ℝ} {f K : Site L → ℝ} {o : Site L}

structure Smooth (S e : ℕ) (o : Y) (M ε : ℝ) (K : Y → ℝ) : Prop where
  positive : ∀ x, 0 ≤ K x
  norm : ∑ x, K x = 1
  amp : ∀ x, |K x| ≤ M/(S:ℝ)^2
  outside : ∀ x ∉ points o S, K x = 0
  shift : ∀ p ∈ grid e, ∑ x, |K (walk x p) - K x| ≤ ε

def avg (K f : Y → ℝ) : ℝ := ∑ x, K x*f x

theorem avg_shift (K f : Y → ℝ) (p : Index) :
    avg K f = ∑ x, K (walk x p)*f (walk x p) :=
  (Equiv.sum_comp (Equiv.addRight ((p.1:Coord L),(p.2:Coord L))) (fun x => K x * f x)).symm

theorem Smooth.recenter (h : Smooth S e o M ε K) (hf : ∀ x, |f x| ≤ 3/2)
    {p : Index} (hp : p ∈ grid e) :
    |avg K f - avg K (fun x => f (walk x p))| ≤ ε*(3/2) := by
  rw [avg_shift K f p,avg,← sum_sub_distrib]
  have hh := mul_le_mul_of_nonneg_right (h.shift p hp) (by norm_num : (0:ℝ) ≤ 3/2)
  rw [sum_mul] at hh
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hh)
  intro x _
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)

theorem block_grid (he : e ≤ L+3) (x : Y) (f : Y → ℝ) :
    block x e f = (1/(e:ℝ)^2) * ∑ p ∈ grid e, f (walk x p) := by
  rw [block,points,sum_image (nodes_inj x he)]
  rfl

theorem avg_block (he : e ≤ L+3) (K f : Y → ℝ) :
    avg K (fun x => block x e f) =
      (1/(e:ℝ)^2) * ∑ p ∈ grid e, avg K (fun x => f (walk x p)) := by
  simp only [avg,block_grid he,mul_left_comm _ (1/(e:ℝ)^2),← mul_sum]
  rw [sum_comm (s:=grid e)]
  simp only [mul_sum]

theorem Smooth.local_avg (h : Smooth S e o M ε K) (he : e ≤ L+3) (h₀ : 0 < e)
    (hf : ∀ x, |f x| ≤ 3/2) :
    |avg K f - avg K (fun x => block x e f)| ≤ ε*(3/2) := by
  have h₁ : 0 < (e:ℝ) := by exact_mod_cast h₀
  have ht : (1/(e:ℝ)^2) * ∑ _p ∈ grid e, avg K f = avg K f := by
    rw [sum_const,grid_size,nsmul_eq_mul,Nat.cast_pow]
    field_simp
  rw [avg_block he,← ht,← mul_sub,← sum_sub_distrib,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(e:ℝ)^2)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_card_nsmul _ _ _ fun _ hp => h.recenter hf hp)) (by positivity)).trans_eq ?_
  rw [nsmul_eq_mul,grid_size,Nat.cast_pow]
  field_simp

theorem Smooth.amplitude (h : Smooth S e o M ε K) (hL : S ≤ L+3)
    (g : Y → ℝ) (a : ℝ) :
    |avg K g - a| ≤ M/(S:ℝ)^2 * ∑ p ∈ grid S, |g (walk o p)-a| := by
  have ht : avg K g - a = ∑ x, K x * (g x - a) := by
    simp only [avg,mul_sub,sum_sub_distrib,← sum_mul,h.norm,one_mul]
  rw [ht,← sum_subset (subset_univ (points o S)) (fun w _ hw => by rw [h.outside w hw,zero_mul]),
    points,sum_image (nodes_inj o hL),mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h.amp _) (abs_nonneg _)

theorem Steady.approx (h : Steady S e v η o r) (hK : Smooth S e o M ε K) (M₀ : 0 ≤ M)
    (hL : S ≤ L+3) (h₀ : 0 < S) (he : e ≤ S) (he₀ : 0 < e) (i : Fin 3) :
    |avg K (spin r i) - block o (2*S) (spin r i)| ≤ ε*(3/2) + M*η := by
  have hg : gap S e o (spin r i) ≤ η*(S:ℝ)^2 :=
    (single_le_sum (f:=fun k => gap S e o (spin r k))
      (fun _ _ => gap_nn ..) (mem_univ i)).trans h.2
  have hp : 0 < (S:ℝ) := by exact_mod_cast h₀
  refine (abs_sub_le _ _ _).trans (add_le_add (hK.local_avg (he.trans hL) he₀
    (spin_bound r i)) ((hK.amplitude hL _ _).trans ?_))
  exact (mul_le_mul_of_nonneg_left hg (by positivity :
    0 ≤ M/(S:ℝ)^2)).trans_eq (by field_simp)

theorem Smooth.avg_bound (h : Smooth S e o M ε K) (r : Space Y) (i : Fin 3) :
    |avg K (spin r i)| ≤ 3/2 := by
  unfold avg
  have hh (x : Y) (_ : x ∈ (univ : Finset Y)) :
      |K x * spin r i x| ≤ K x * (3/2) := by
    rw [abs_mul,abs_of_nonneg (h.positive x)]
    exact mul_le_mul_of_nonneg_left (spin_bound ..) (h.positive x)
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hh).trans_eq
    (by rw [← sum_mul,h.norm,one_mul]))

theorem Steady.lower (h : Steady S e v η o r) (hK : Smooth S e o M ε K) (M₀ : 0 ≤ M)
    (hL : 2*S ≤ L+3) (h₀ : 0 < S) (he : e ≤ S) (he₀ : 0 < e) :
    v - 9*(ε*(3/2) + M*η) ≤ ∑ i, avg K (spin r i)^2 := by
  have hh (i : Fin 3) : block o (2*S) (spin r i)^2 ≤
      avg K (spin r i)^2 + 3*(ε*(3/2) + M*η) := by
    have hx := h.approx hK M₀ (by omega) h₀ he he₀ i
    rw [abs_sub_comm] at hx
    exact (sq_gap (block_bound (spin_bound r i) o (by omega : 0 < 2*S) hL)
      (hK.avg_bound r i)).trans (by linarith only [hx])
  have hx := h.1.trans (sum_le_sum (s:=univ) fun i _ => hh i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hx
  push_cast at hx
  linarith only [hx]

theorem Steady.compare {K' : Y → ℝ}
    (h : Steady S e v η o r) (hK : Smooth S e o M ε K) (hK' : Smooth S e o M ε K')
    (M₀ : 0 ≤ M) (hL : S ≤ L+3) (h₀ : 0 < S) (he : e ≤ S) (he₀ : 0 < e)
    (i : Fin 3) :
    |avg K (spin r i) - avg K' (spin r i)| ≤ 2*(ε*(3/2) + M*η) := by
  rw [two_mul]
  have hh := h.approx hK' M₀ hL h₀ he he₀ i
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ _ _).trans (add_le_add (h.approx hK M₀ hL h₀ he he₀ i) hh)

end Signal
end Hubbard
