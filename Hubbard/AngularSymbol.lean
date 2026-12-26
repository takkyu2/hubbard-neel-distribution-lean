module

public import Hubbard.GridSubset

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY Finset
open scoped ComplexConjugate
namespace Hubbard.Electron
open Fermion
namespace Readout
open Rotations Record Record.Signal Trig
variable {X : Type} [Fintype X] {G : Lattice X} {a : Vector}
  {Y : Finset X} {H : ℕ} {b x ξ A B θ : ℝ} {f g : Space X → ℂ}

def dot (p q : Vector) : ℝ := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

def cross (p q : Vector) : Vector :=
  (p.2.1*q.2.2-p.2.2*q.2.1,p.2.2*q.1-p.1*q.2.2,p.1*q.2.1-p.2.1*q.1)

def measured (d : Axis) : Vector := (mx d,my d,mz d)

theorem dot_cross (p q : Vector) : dot p (cross p q) = 0 := by
  unfold dot cross
  ring

theorem cross_sq (p q : Vector) :
    dot (cross p q) (cross p q) = dot p p * dot q q - dot p q ^ 2 := by
  unfold dot cross
  ring

theorem dot_unit (ha : Direction a) : dot a a = 1 := by simpa [dot,Direction,pow_two] using ha

theorem cross_det (p q : Vector) (d e : Axis) :
    axisValue p d * axisValue q e - axisValue p e * axisValue q d = wedge (cross p q) d e := by
  unfold axisValue cross wedge
  ring

theorem wedge_bound (ha : Direction a) (d e : Axis) : |wedge a d e| ≤ 9/4 := by
  let v := cross (measured d) (measured e)
  have h (p : Vector) : 0 ≤ dot p p := by
    simp only [dot,← sq]
    positivity
  have hh (p : Axis) : dot (measured p) (measured p) = 9/4 := by
    simpa only [measured,dot,← sq] using m_norm p
  have hq := h (cross a v)
  rw [cross_sq,dot_unit ha,one_mul] at hq
  have hv : dot v v ≤ 9/4 * (9/4) := by
    rw [show v = _ from rfl,cross_sq,hh,hh]
    exact sub_le_self _ (sq_nonneg _)
  change |dot a v| ≤ _
  exact le_of_sq_le_sq (by rw [sq_abs];linarith) (by norm_num)

theorem Oriented.bound {S : Scope X (Space X)} {u : ℝ → Vector} (h : Oriented G S H u) :
    S.bounded (9/4) := by
  intro i j _ φ r
  rw [h.cross]
  exact wedge_bound (h.unit φ) _ _

theorem Oriented.symbol {S : Scope X (Space X)} {u : ℝ → Vector}
    {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {C : Space X → Prop} {n : ℕ}
    {P : Panel ι (Space X)} {Q : Panel κ (Space X)}
    (h : Oriented G S H u) (hm : S.b*x ≤ θ) (hx : x ≤ ξ) (hx' : 0 ≤ x)
    (hp : P.Valid S C A) (hq : Q.Valid S C B)
    (hp' : ∀ t i, ‖P.x t i‖ ≤ 8) (hq' : ∀ t i, ‖Q.x t i‖ ≤ 8)
    (hc : ∀ j < P.r, ∀ k < Q.r, Cross S C P j Q k n) :
    ∀ᶠ N : ℕ in atTop, ∃ D,
      GridTest G u S.Y H N θ ξ (2 * contrastCost P.r Q.r n A B) D ∧
      (∀ t, |D t| ≤ 9/4 * (2 * contrastCost P.r Q.r n A B)) ∧
      ∀ t, C t → |(Q.primitive t).re - (P.primitive t).re - D t| ≤
        (1/2)^P.h * (Q.r*B) + P.r*A * (1/2)^Q.h +
        tailError S.σ x (9/4) (contrastCost P.r Q.r n A B) := by
  filter_upwards [eventually_gt_atTop 0,hp.represent hq hp' hq' hc h.bound (by norm_num) hx']
    with N hn hh
  obtain ⟨g,hg,he⟩ := hh
  refine ⟨_,GridTest.real (fun i => h.aligned hm hx (hg i)),fun t =>
    (Complex.abs_re_le_norm _).trans (Focus.mean hg h.bound (by norm_num) hn t),fun t ht => ?_⟩
  simpa only [Complex.sub_re] using (Complex.abs_re_le_norm _).trans (he t ht)

end Readout
end Hubbard.Electron
