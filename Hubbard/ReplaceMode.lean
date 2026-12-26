module

public import Hubbard.FiniteModes

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Set
namespace Hubbard.ChargeFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d T r P ε : ℝ}


variable [CompleteSpace E]




variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem solve_map (L : E →L[ℝ] F) (d a : ℝ) (v : E) {g : ℝ → E}
    (hg : Continuous g) (t : ℝ) :
    L (solve d a v g t) = solve d a (L v) (fun s => L (g s)) t := by
  have hi : Continuous (fun s => Real.exp (-(d*s)) • g s) := by fun_prop
  rw [solve,solve,map_smul,map_add,map_smul,
    ← L.intervalIntegral_comp_comm (hi.intervalIntegrable a t)]
  simp only [map_smul]

namespace Tree
variable {I : Type*} (D : Tree I)

theorem predict_cont (T r : ℝ) (v : I → E) (n : ℕ) (i : I) :
    Continuous (D.predict T r v n i) := by
  cases n
  · exact continuous_const
  exact continuous_iff_continuousAt.mpr fun _ => (derivative ..).continuousAt

theorem predict_map (L : E →L[ℝ] F) (T r : ℝ) (v : I → E) (n : ℕ) (i : I) (t : ℝ) :
    L (D.predict T r v n i t) = D.predict T r (fun j => L (v j)) n i t := by
  induction n generalizing i t with
  | zero => exact map_zero L
  | succ n ih =>
    have hc : Continuous (D.coupling r (D.predict T r v n) i) := by
      unfold coupling
      exact continuous_const.smul (continuous_finsetSum _ (fun j _ => D.predict_cont ..))
    rw [predict,predict]
    split <;> rw [solve_map _ _ _ _ hc] <;> simp only [map_zero,coupling,map_smul,map_sum,ih] <;> rfl

variable {D} {q : ℕ} {f g : I → ℝ → E}

/-- Finite-order substitution at one end. Only nonnegative modes of the
terminal family are read; its negative modes need not agree at all. -/
theorem Runs.replace (h : D.Runs T r ε q f g) (hc : D.Cost q P) (hp : 0 ≤ P) (hε : 0 ≤ ε)
    (hr : |r| * P ≤ 1/8) (ht : 0 ≤ T) {i : I} (hi : D.degree i = 0)
    (L : F →L[ℝ] E) (v : I → F)
    (hv : ∀ j, 0 ≤ D.mode j → f j T = L (v j)) :
    ‖f i T - L (D.predict T r v q i T)‖ ≤
      D.weight i * (Real.exp (-T/4) + err P r ε q) := by
  rw [predict_map,← predict_agree (D:=D) (v:=fun j => f j T) hv]
  exact h.estimate hc hp hε hr (by simp [hi]) T ⟨ht,le_rfl⟩

end Tree
end Hubbard.ChargeFlow
