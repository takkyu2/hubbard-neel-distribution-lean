module

public import Hubbard.MomentProbe

@[expose] public section
noncomputable section
open Classical Set Filter Topology
namespace Hubbard.ChargeFlow.Tree

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : Tree I)
    {q n : ℕ} {T P M r : ℝ} {v : I → E} {i : I}

def inflate (M : ℝ) : Tree I where
  mode := D.mode
  gap := D.gap
  children := D.children
  degree := D.degree
  step := D.step
  weight i := |M| * 2^D.degree i * D.weight i
  nonneg i := mul_nonneg (by positivity) (D.nonneg _)

omit [CompleteSpace E] in
theorem predict_inflate (M T r : ℝ) (v : I → E) (n : ℕ) :
    (D.inflate M).predict T r v n = D.predict T r v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [predict,predict,ih]
    rfl

variable {D}

theorem Cost.inflate (h : D.Cost q P) (M : ℝ) : (D.inflate M).Cost q (2*P) := by
  intro i hi
  change ∑ j ∈ D.children i, |M| * 2^D.degree j * D.weight j ≤
    2 * P * (|M| * 2^D.degree i * D.weight i)
  refine (Finset.sum_congr rfl (fun j hj => congrArg (fun d => |M| * 2^d * D.weight j)
    (D.step i j hj))).trans_le ?_
  rw [← Finset.mul_sum,pow_succ]
  exact (mul_le_mul_of_nonneg_left (h i hi) (by positivity)).trans_eq (by ring)

theorem Runs.low_mode {f : I → ℝ → E}
    (h : D.Runs T r 0 q f (fun _ _ => 0)) (hc : D.Cost q P) (hP : 0 ≤ P)
    (hr : |r| * P ≤ 1/8) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hv : ∀ j, D.degree j ≤ q → 0 ≤ D.mode j →
      ‖f j T‖ ≤ M * 2^D.degree j * D.weight j)
    (hi : D.degree i = 0) (hg : D.mode i < 0) :
    ‖f i T‖ ≤ D.weight i * (Real.exp (-T/4) + (4*(|r| * P))^q + 8*(|r| * P)*M) := by
  have ha := h.estimate hc hP le_rfl hr (n:=q) (i:=i) (by simp [hi]) T ⟨hT,le_rfl⟩
  have hb := negative_bound (v:=fun j => f j T) (n:=q) (i:=i) (hc.inflate M) (by positivity)
    (show |r| * (2*P) ≤ 1/4 by linarith only [hr])
    (fun j hj hj' => by
      change ‖f j T‖ ≤ |M| * 2^D.degree j * D.weight j
      rw [abs_of_nonneg hM]
      exact hv j hj hj')
    (show D.degree i + q ≤ q by simp [hi]) hg T ⟨hT,le_rfl⟩
  rw [predict_inflate] at hb
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add ha hb).trans_eq ?_)
  simp only [inflate,hi,pow_zero,err,abs_of_nonneg hM]
  ring

end Hubbard.ChargeFlow.Tree
