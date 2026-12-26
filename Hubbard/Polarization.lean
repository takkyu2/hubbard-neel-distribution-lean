module

public import Hubbard.Joint

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard
namespace Mixed

variable {D : Type} [AddCommGroup D] [Module ℝ D]

structure Symmetric (F : List D → ℝ) : Prop where
  perm : ∀ {w v}, List.Perm w v → F w = F v
  linear : ∀ (x y : D) (t : ℝ) (w : List D), F ((x+t • y)::w) = F (x::w) + t * F (y::w)

variable {F : List D → ℝ}

theorem Symmetric.step (h : Symmetric F) (a b : D) (w : List D) (k : ℕ) (t : ℝ) :
    F (List.replicate (k+1) (a+t • b) ++ w) =
    F (List.replicate k (a+t • b) ++ a::w) + t * F (List.replicate k (a+t • b) ++ b::w) := by
  rw [List.replicate_succ,List.cons_append,h.linear]
  rw [h.perm List.perm_middle,h.perm (List.perm_middle (a:=b))]

theorem Symmetric.derivative (h : Symmetric F) (a b : D) (k : ℕ) (w : List D) :
    HasDerivAt (fun t : ℝ => F (List.replicate (k+1) (a+t • b) ++ w))
      (((k:ℝ)+1)*F (List.replicate k a ++ b::w)) 0 := by
  induction k generalizing w with
  | zero =>
    simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,h.linear]
    simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (F (b::w))).const_add (F (a::w)))
  | succ k ih =>
    simp_rw [h.step a b w (k+1)]
    have he := (ih (a::w)).add ((hasDerivAt_id' (0:ℝ)).mul (ih (b::w)))
    have hp : F (List.replicate k a ++ b::a::w) = F (List.replicate (k+1) a ++ b::w) := by
      rw [List.replicate_succ,List.cons_append]
      apply h.perm
      exact ((List.Perm.swap a b w).append_left _).trans List.perm_middle
    rw [hp] at he
    simp only [zero_smul,add_zero,zero_mul,one_mul, Nat.cast_succ] at he ⊢
    rw [add_mul _ 1,one_mul]
    exact he

theorem Symmetric.polarize (h : Symmetric F)
    (hz : ∀ (k : ℕ) (a : D), F (List.replicate k a) = 0) (w : List D) : F w = 0 := by
  suffices hh : ∀ (v : List D) (k : ℕ) (a : D), F (List.replicate k a ++ v) = 0 from
    hh w 0 0
  intro v
  induction v with
  | nil => simpa using hz
  | cons b w ih =>
    intro k a
    have he := h.derivative a b k w
    have hh : HasDerivAt (fun t : ℝ => F (List.replicate (k+1) (a+t • b) ++ w)) 0 0 := by
      simp_rw [ih]
      exact hasDerivAt_const _ _
    exact (mul_eq_zero.mp (he.unique hh)).resolve_left (by positivity)

end Mixed
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard
namespace Mixed

def nullSpace : Submodule ℝ (ℕ → ℂ) where
  carrier := {x | Tendsto x atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro x y hx hy
    change Tendsto x atTop (𝓝 0) at hx
    change Tendsto y atTop (𝓝 0) at hy
    change Tendsto _ atTop (𝓝 0)
    simpa only [add_zero] using! hx.add hy
  smul_mem' := by
    intro r x hx
    change Tendsto x atTop (𝓝 0) at hx
    change Tendsto _ atTop (𝓝 0)
    simpa only [smul_zero] using! hx.const_smul r

variable {D : Type} [AddCommGroup D] [Module ℝ D]

theorem recover (G : List D → ℕ → ℂ)
    (hp : ∀ {w v}, List.Perm w v → Tendsto (G w - G v) atTop (𝓝 0))
    (hl : ∀ (a b : D) (t : ℝ) (w : List D), G ((a + t • b)::w) = G (a::w) + t • G (b::w))
    (hz : ∀ (k : ℕ) (a : D), Tendsto (G (List.replicate k a)) atTop (𝓝 0))
    (w : List D) : Tendsto (G w) atTop (𝓝 0) := by
  change G w ∈ nullSpace
  by_contra h
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem h
  have hs : Symmetric (fun v => f (G v)) := by
    constructor
    · intro u v huv
      have he : f (G u - G v) = 0 := hk (show G u - G v ∈ nullSpace from hp huv)
      rw [map_sub] at he
      exact sub_eq_zero.mp he
    intro a b t u
    rw [hl,map_add,map_smul,smul_eq_mul]
  exact hf (hs.polarize (fun k a => hk (show G _ ∈ nullSpace from hz k a)) w)

end Mixed
end Hubbard
