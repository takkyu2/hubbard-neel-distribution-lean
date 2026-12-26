module

public import Hubbard.UniformPreparation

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

/-- One set of scales works at all volumes; the initial ranks are chosen
before the volume and the state. -/
theorem scales : ScaleSelection := by
  intro x b hx hb N
  obtain ⟨Q,hx',hb'⟩ := design hx hb
  subst x
  subst b
  obtain ⟨n₁,h₁⟩ := eventually_atTop.1 (prepared Q)
  obtain ⟨n₂,h₂⟩ := eventually_atTop.1 (lowerRank_top.eventually (eventually_ge_atTop N))
  obtain ⟨H,hH,hm⟩ := (enough_at.and (eventually_ge_atTop (max N (max n₁ n₂)))).exists
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.1 (lowerRank_top.eventually (eventually_ge_atTop (2*H)))
  refine ⟨H,max H b₀,Q.atlas H,by omega,by omega,Q.simple N H,?_,
    (accurate Q).mono (fun j hj => hj.visible hH)⟩
  intro L j hj hl
  refine ⟨Q.stage H j,Q.funds H j,rfl,rfl,fun _ _ => rfl,
    h₁ j (by omega) hH hj hl,h₂ j (by omega),?_⟩
  change max H b₀ < j → 2*H ≤ lowerRank j
  intro hg
  exact hb₀ j (by omega)

/-- The lower inequality for arbitrary joint strong-coupling limits. -/
theorem lowerComparison : LowerComparison := scales.lower

end Hubbard.Compass.Scaling
