module

public import Hubbard.ExplicitFunds

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass.Scaling
open Electron Electron.Readout Rotations Record Trig Weave Flux Cascade
variable {c C x b y z m h σ δ η α β u v w d t : ℝ}
    {i j k l a r n H N L p : ℕ} {A : Stage} {B : Allowance} {P : Atlas}
    {F : Finset Plane}
variable {Q : Design}

set_option maxRecDepth 4096

structure Resources (Q : Design) (r : ℕ) : Prop where
  span : Span Q r
  model : UniformMesh Q.m Q.decay (mesh r) 100
  clip : Levels (mesh r) Q.m Q.C
  mesh : 8*Q.C ≤ (Scaling.mesh r:ℝ)
  growth : 392*10000*(Q.C+1) ≤ Q.m*Q.t*depth r

theorem resources (Q : Design) : ∀ᶠ r : ℕ in atTop, Resources Q r := by
  have hn := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp mesh_top
  have ha := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp depth_top
  have ht := ha.const_mul_atTop (mul_pos Q.pos Q.error)
  have he := tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 63 ≠ (0:ℕ))).comp hn)
  filter_upwards [span_at Q,mesh_top.eventually Q.uniform,he.eventually (eventually_ge_atTop Q.C),
    hn.eventually (eventually_ge_atTop (8*Q.C)),ht.eventually (eventually_ge_atTop
      (392*10000*(Q.C+1)))] with r hr hv he hm ht
  exact ⟨hr,hv,⟨Q.pos,Q.clip,he⟩,hm,ht⟩

theorem Resources.cash (g : Resources Q r) (hH : Enough H) (hr : H < r) :
    10000*(Q.C+1)*allowance r ≤ Q.m*Q.amp H r := by
  have hd := g.span.tall.depth_pos
  have h₁ : Q.t ≤ 392*(depth r:ℝ)*Q.amp H r :=
    amplitude_slow Q.pos Q.unit Q.error hH hr
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ Q.pos.le) hd.le
  rw [allowance,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith only [g.growth,h₂]

theorem Resources.delta (g : Resources Q r) (hH : Enough H) (hr : H < r) :
    8*Q.C*allowance r + 4*allowance r ≤ Q.delta H r := by
  have h₁ := mul_le_mul_of_nonneg_left (Q.sigma_bounds H r).1 Q.pos.le
  have h₂ := g.span.tall.allowance_pos
  unfold Design.delta
  linarith only [h₁,h₂,g.cash hH hr,mul_pos Q.C_pos h₂]

theorem Resources.input (g : Resources Q r) (hH : Enough H) (hr : H < r) :
    Q.beta H r ≤ Q.sigma H r := by
  have h₁ : Q.amp H (lowerRank r) ≤ (1+Q.m/24)*Q.amp H r :=
    amplitude_loss Q.pos Q.unit Q.error hH hr
  have h₂ := g.span.tall.below (show depth r ≤ lowerRank r by unfold lowerRank;omega)
  have h₃ := g.span.tall.allowance_pos
  have h₄ := (reserve_limit (g.span.nonneg H) ((Q.stage H r).child (thinRank r))).2
  unfold Design.maxTol at h₄
  unfold Design.beta Design.sigma Design.maxTol
  linarith only [g.cash hH hr,h₁,h₂,h₃,h₄,mul_pos Q.C_pos h₃]

theorem Design.pay (Q : Design) (hH : Enough H) (hr : H < r) :
    Q.base H r + 150*Q.amp H (mainRank r) ≤ Q.base H (mainRank r) := by
  have h : Q.amp H r = (1-Q.m/64)*Q.amp H (mainRank r) := amplitude_next hH hr
  have e : 10000/Q.m*Q.amp H r =
      10000/Q.m*Q.amp H (mainRank r) - (10000/64)*Q.amp H (mainRank r) := by
    rw [h]
    have := Q.pos
    field_simp
  unfold Design.base
  linarith only [e,Q.amp_pos H (mainRank r)]

theorem Span.promote_length (g : Span Q r) (hH : Enough H) (hr : H < r) :
    Q.base H r ≤ Q.base H (mainRank r)-slack (mainRank r)-34*Q.sigma H r := by
  have h := (g.accurate _ (g.tall.order H).1).pad hH
  linarith only [h,Q.pay hH hr,Q.decreasing hH (g.tall.lt.le),
    (Q.sigma_bounds H r).2,Q.amp_pos H r]

theorem Accurate.spread (g : Accurate Q r) (hH : Enough H) (hr : H < r) :
    4*(Q.rule H r).tol + 2*(Q.rule H r).osc ≤ (Q.rule H r).diam := by
  simp only [Design.rule,ite_eq_right (not_le_of_gt hr)]
  linarith only [g.osc hH,Q.amp_pos H r]

end Hubbard.Compass.Scaling
