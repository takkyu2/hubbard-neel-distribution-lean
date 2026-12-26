module

public import Hubbard.CheckSpin
public import Hubbard.CheckSpectral
public import Hubbard.SurfaceMoments
public import Hubbard.PhysicalWords
public import Hubbard.BothOrders
public import Hubbard.CouplingFirst

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open scoped ComplexConjugate Matrix
namespace Hubbard.Interface
open HalfFilled
variable {m : ℕ} {o : HalfFilled.Order m} {t u : ℝ} {i : HalfFilled.Box}
  {v w : HalfFilled.Ket m} {A : HalfFilled.Operator m} {μ : ProbabilityMeasure ℝ}

def extend (j : Problem.Instance) : Box :=
  ⟨j.L+2,j.even,j.o,j.t,j.u,j.ht,j.hu,j.v,j.w,j.rep,j.att⟩

theorem large (i : Box) (hs : 4 ≤ i.side) : ∃ j, extend j = i := by
  rcases i with ⟨m,h,o,t,u,ht,hu,v,w,hv,hw⟩
  change 4 ≤ m+1 at hs
  obtain ⟨l,rfl⟩ : ∃ l, m = l+2 := ⟨m-2,by omega⟩
  exact ⟨⟨l,h,o,t,u,ht,hu,v,w,hv,hw⟩,rfl⟩

theorem tail {s : ℕ → Box} (hs : Joint s) :
    ∃ (N : ℕ) (f : ℕ → Problem.Instance), Problem.Simultaneous f ∧
      ∀ n, extend (f n) = s (n+N) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.1.eventually (eventually_ge_atTop 4))
  choose f hf using fun n => large (s (n+N)) (hN _ (by omega))
  refine ⟨N,f,⟨?_,?_⟩,hf⟩
  · exact ((tendsto_add_atTop_iff_nat N).mpr hs.1).congr fun n =>
      congrArg Box.side (hf n).symm
  exact ((tendsto_add_atTop_iff_nat N).mpr hs.2).congr fun n =>
    congrArg Box.ratio (hf n).symm

theorem interval {r : ℝ} {hr : 0 < r} {ν : ℕ → ProbabilityMeasure ℝ}
    (h : Tendsto ν atTop (𝓝 (Weak.uniform r hr))) : IntervalLaw r ν := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h
  intro g
  have ht := h g
  rw [Weak.integral_uniform,Weak.expectation,intervalIntegral.integral_of_le (by linarith : -r ≤ r)] at ht
  exact ht

theorem area_eq (as : List Axis) : surfaceMoment as = Problem.surfaceMoment as := by
  unfold surfaceMoment Problem.surfaceMoment
  rw [Problem.normalizedSurface,ProbabilityMeasure.coe_mk,integral_smul_measure,
    ENNReal.toReal_inv,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem finite_claim : FiniteClaim := by
  refine ⟨ground_exists,fun i => ⟨pair i,words i,common_law i,charge_law i⟩,?_⟩
  obtain ⟨s,hs⟩ := Problem.realized.2
  exact ⟨extend ∘ s,hs⟩

variable {s : ℕ → Box}

theorem scalars (hs : Joint s) : ScalarClaim s := by
  obtain ⟨N,f,hf,he⟩ := tail hs
  have hq : Tendsto (fun n => (s n).q) atTop (𝓝 (HalfFilled.R^2)) := by
    apply (tendsto_add_atTop_iff_nat N).mp
    exact hf.neel.1.congr fun n => congrArg Box.q (he n)
  refine ⟨hq,?_⟩
  rw [show 2 * HalfFilled.R^2 / 3 = (2/3:ℝ) * HalfFilled.R^2 by ring]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (hq.const_mul (2/3))).congr fun n => (pair (s n)).symm

theorem moments (hs : Joint s) : MomentClaim s := by
  obtain ⟨N,f,hf,he⟩ := tail hs
  have lim (F : Box → ℝ) {r : ℝ}
      (h : Tendsto (fun n => F (extend (f n))) atTop (𝓝 r)) :
      Tendsto (fun n => F (s n)) atTop (𝓝 r) :=
    (tendsto_add_atTop_iff_nat N).mp (h.congr fun n => congrArg F (he n))
  obtain ⟨hm,hc,hk⟩ := hf.targets.2.1
  refine ⟨fun a ha k => ?_,fun k => lim (fun i => i.chargeMoment k) (hc k),
    lim (fun i => i.moment (0,0,1) 4 / (i.moment (0,0,1) 2)^2) hk⟩
  obtain ⟨heven,hodd,hp⟩ := hm a ha k
  exact ⟨lim (fun i => i.moment a (2*k)) heven,lim (fun i => i.moment a (2*k+1)) hodd,
    lim (fun i => i.pairMoment a k) hp⟩

theorem mixed (hs : Joint s) : MixedClaim s := by
  obtain ⟨N,f,hf,he⟩ := tail hs
  intro as
  rw [area_eq]
  obtain ⟨h₁,h₂⟩ := hf.surface_moments as
  constructor <;> apply (tendsto_add_atTop_iff_nat N).mp
  · exact h₁.congr fun n => congrArg (fun i : Box => i.spinWord as) (he n)
  exact h₂.congr fun n => congrArg (fun i : Box => i.pairWord as) (he n)

theorem laws (hs : Joint s) : LawClaim s := by
  obtain ⟨N,f,hf,he⟩ := tail hs
  constructor
  · intro a ha μ hm
    apply interval (hr := radius_pos)
    apply (tendsto_add_atTop_iff_nat N).mp
    refine (hf.spin_law a ha _ (fun n => (f n).read_spin ha)).congr fun n => ?_
    have h := hm (n+N)
    rw [← he n] at h
    rcases h with h|h
    · exact Electron.Measured.unique ((f n).read_spin ha)
        ((spectral_iff (rep (extend (f n))).1).mp h)
    exact Electron.Measured.unique ((f n).read_eta ha)
      ((spectral_iff (att (extend (f n))).1).mp h)
  intro ν hn
  apply interval (hr := mul_pos (by norm_num : (0:ℝ) < 2) radius_pos)
  apply (tendsto_add_atTop_iff_nat N).mp
  refine (hf.charge_law _ (fun n => (f n).read_charge)).congr fun n => ?_
  have h := hn (n+N)
  rw [← he n] at h
  exact Electron.Measured.unique (f n).read_charge
    ((spectral_iff (att (extend (f n))).1).mp h)

/-- The Mathlib-only specification, for every positive even side and
every joint sequence of canonical ground states. -/
theorem solution : HalfFilled.Target :=
  ⟨radius_pos,radius_lower,Problem.complete.2.2.2.1.2.1,spin_claim,finite_claim,
    fun _ h => ⟨scalars h,moments h,laws h,mixed h⟩⟩

end Hubbard.Interface
