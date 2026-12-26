module

public import Hubbard.ProbeBudget

@[expose] public section
noncomputable section
open Classical Set Filter Topology
namespace Hubbard.ChargeFlow

variable {q n k N : ℕ} {T P r u : ℝ}


variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Tree I} {f : I → ℝ → ℝ → E}

def blend (p : Probe n) (f : I → ℝ → ℝ → E) (i : I) (s : ℝ) :=
    p.read (fun t => f i t s)

omit [CompleteSpace E] in
theorem blend_eq (p : Probe n) (f : I → ℝ → ℝ → E) (i : I) :
    blend p f i = (fun s => ∑ j, p.coef j • f i (p.point j) s) := rfl

omit [CompleteSpace E] in
theorem blend_coupling (p : Probe n) (D : Tree I) (r : ℝ) (i : I) (s : ℝ) :
    p.read (fun t => D.coupling r (fun j => f j t) i s) =
      D.coupling r (blend p f) i s := by
  simp only [Tree.coupling,blend,Probe.read,Finset.smul_sum,smul_comm (-r)]
  exact Finset.sum_comm

omit [CompleteSpace E] in
theorem gather (p : Probe n)
    (h : ∀ t ∈ Icc 0 1, D.Runs T r 0 q (fun j => f j t) (fun _ _ => 0)) :
    D.Runs T r 0 q (blend p f) (fun _ _ => 0) := by
  refine ⟨fun i hi s hs => p.read_bound (D.nonneg i)
    (fun t ht => (h t ht).bounded i hi s hs),by simp,?_⟩
  intro i hi s hs
  let g (t : ℝ) := D.mode i • f i t s + D.coupling r (fun j => f j t) i s
  have hd : HasDerivAt (blend p f i) (p.read g) s := by
    rw [blend_eq,Probe.read]
    refine HasDerivAt.fun_sum (fun j _ => ?_)
    have he := (h _ (p.inside j)).evol i hi s hs
    rw [add_zero] at he
    exact he.const_smul _
  unfold g at hd
  rw [Probe.plus,Probe.scale,blend_coupling] at hd
  rw [add_zero]
  exact hd

end Hubbard.ChargeFlow
