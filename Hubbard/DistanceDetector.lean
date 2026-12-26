module

public import Hubbard.ObservedContraction

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}
variable {ι : Type} {I J : Finset ι} {f g : ι → Vector} {w₀ w₁ : ι → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {q : Plane} {ℓ : ℝ}
variable {X Y : Type} [PseudoMetricSpace Y] {U : Set X} {ϕ : Space X → Y}
  {P : Space X → Prop} {R R' : Space X}



/-- Test a hard success rule by distance between its finite readouts.
A rule impossible for every input gives the constant penalty one. -/
def detector (ϕ : Space X → Y) (P : Space X → Prop) (δ : ℝ) (R : Space X) : ℝ :=
  if (Set.ofPred P).Nonempty then Metric.infDist (ϕ R) (ϕ '' Set.ofPred P) / δ else 1

theorem detector_success (h : P R) (ϕ : Space X → Y) (δ : ℝ) :
    detector ϕ P δ R = 0 := by
  rw [detector,ite_eq_left (show (Set.ofPred P).Nonempty from ⟨R,h⟩),
    Metric.infDist_zero_of_mem (Set.mem_image_of_mem ϕ (show R ∈ Set.ofPred P from h)),zero_div]

theorem detector_nn (hd : 0 ≤ δ) (P : Space X → Prop) (ϕ : Space X → Y) (R : Space X) :
    0 ≤ detector ϕ P δ R := by
  unfold detector
  split
  · exact div_nonneg Metric.infDist_nonneg hd
  norm_num

theorem detector_cont (h : Continuous ϕ) (P : Space X → Prop) (δ : ℝ) :
    Continuous (detector ϕ P δ) := by
  unfold detector
  by_cases hP : (Set.ofPred P).Nonempty <;> simp only [hP,ite_true,ite_false]
  · exact ((Metric.lipschitz_infDist_pt _).continuous.comp h).div_const _
  exact continuous_const

theorem detector_dep (h : DependsOn ϕ U) (P : Space X → Prop) (δ : ℝ) :
    DependsOn (detector ϕ P δ) U := by
  intro r r' he
  unfold detector
  rw [h he]



theorem detector_buffer (hd : 0 < δ) (h : detector ϕ P δ R < 3/4) :
    ∃ r, P r ∧ dist (ϕ R) (ϕ r) ≤ δ := by
  unfold detector at h
  split at h
  · rename_i hP
    have hv := (div_lt_iff₀ hd).mp h
    obtain ⟨y,⟨r,hr,rfl⟩,hy⟩ := (Metric.infDist_lt_iff (hP.image ϕ)).mp hv
    exact ⟨r,hr,by linarith only [hy,hd]⟩
  norm_num at h

theorem detector_lip (hd : 0 < δ) (h : dist (ϕ R) (ϕ R') ≤ b)
    (P : Space X → Prop) :
    |detector ϕ P δ R - detector ϕ P δ R'| ≤ b/δ := by
  unfold detector
  split
  · rw [← sub_div,abs_div,abs_of_pos hd]
    apply div_le_div_of_nonneg_right _ hd.le
    have hl := (Metric.lipschitz_infDist_pt (ϕ '' Set.ofPred P)).dist_le_mul (ϕ R) (ϕ R')
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hl
    exact hl.trans h
  rw [sub_self,abs_zero]
  exact div_nonneg (dist_nonneg.trans h) hd.le



structure Sensor (U : Set X) (b : ℝ) (ϕ : Space X → Y) : Prop where
  cont : Continuous ϕ
  dep : DependsOn ϕ U
  site : ∀ i, ∀ r r' : Space X, (∀ j, j ≠ i → r j = r' j) → dist (ϕ r) (ϕ r') ≤ b

theorem Sensor.cost (h : Sensor U b ϕ) (hd : 0 < δ) (P : Space X → Prop) :
    SiteBound (detector ϕ P δ) (fun _ => b/δ) :=
  fun i r r' hy => detector_lip hd (h.site i r r' hy) P

theorem Sensor.weaken (h : Sensor U b ϕ) {V : Set X} (hu : U ⊆ V) (hb : b ≤ c) :
    Sensor V c ϕ := ⟨h.cont,fun _ _ he => h.dep (fun i hi => he i (hu hi)),
      fun i r r' hy => (h.site i r r' hy).trans hb⟩

theorem sensor_pi [Fintype ι] {A : ι → Space X → Y} (hb : 0 ≤ b)
    (h : ∀ i, Sensor U b (A i)) : Sensor U b (fun r i => A i r) :=
  ⟨continuous_pi fun i => (h i).cont,fun _ _ he => funext fun i => (h i).dep he,
    fun j r r' hy => (dist_pi_le_iff hb).mpr fun i => (h i).site j r r' hy⟩



theorem Sensor.product {Z : Type} [PseudoMetricSpace Z] {ψ : Space X → Z}
    (h : Sensor U b ϕ) (g : Sensor U b ψ) :
    Sensor U b (fun r => (ϕ r,ψ r)) :=
  ⟨h.cont.prodMk g.cont,fun _ _ he => Prod.ext (h.dep he) (g.dep he),
    fun i r r' hy => max_le (h.site i r r' hy) (g.site i r r' hy)⟩

def failure (ϕ : Space X → Y) (P : Space X → Prop) (δ : ℝ) :=
  {R | 0 < detector ϕ P δ R}

theorem failure_meas [Fintype X] (h : Continuous ϕ) (P : Space X → Prop) (δ : ℝ) :
    MeasurableSet (failure ϕ P δ) :=
  (isOpen_lt continuous_const (detector_cont h P δ)).measurableSet

theorem failure_subset (ϕ : Space X → Y) (P : Space X → Prop) (δ : ℝ) :
    failure ϕ P δ ⊆ {r | ¬P r} :=
  fun _ hr hp => (ne_of_gt hr) (detector_success hp ϕ δ)


end Hubbard.Compass
