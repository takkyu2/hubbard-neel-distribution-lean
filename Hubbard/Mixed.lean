module

public import Hubbard.Ordered
public import Hubbard.Rotations

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard
namespace Mixed
open XY.Square Rotations
variable {p : ProbabilityMeasure Direction}

structure Uniform (p : ProbabilityMeasure Direction) : Prop where
  meridian : ∀ t, p.map (tilt t) = p
  axial : p.map quarter = p

def linear (a : V3) : C(Direction,ℝ) := a.1 • X + a.2.1 • Y + a.2.2 • Z

theorem linear_apply (a : V3) (d : Direction) :
    linear a d = a.1 * X d + a.2.1 * Y d + a.2.2 * Z d := rfl

def sphere (p : ProbabilityMeasure Direction) (w : List V3) : ℝ :=
  Angular.E (p : Measure Direction) ((w.map linear).prod)

theorem sphere_perm {v w : List V3} (h : w.Perm v) : sphere p w = sphere p v := by
  rw [sphere,sphere,(h.map linear).prod_eq]

theorem sphere_linear (a b : V3) (r : ℝ) (w : List V3) :
    sphere p ((a+r • b)::w) = sphere p (a::w) + r * sphere p (b::w) := by
  have hl : linear (a+r • b) = linear a + r • linear b := by
    ext d
    simp [linear_apply]
    ring
  simp only [sphere,List.map_cons,List.prod_cons,hl,add_mul,smul_mul_assoc,map_add,map_smul,
    smul_eq_mul]

theorem sphere_power (a : V3) (k : ℕ) :
    sphere p (List.replicate k a) =
      ∫ d, (linear a d)^k ∂(p : Measure Direction) := by
  simp [sphere]

theorem projection {a : V3} (ha : Electron.Direction a) :
    ∃ t u, ∀ d, linear a d = Z (tilt t (quarter (tilt u d))) := by
  have hh : Electron.Direction (a.2.2,a.1,a.2.1) := by
    change a.2.2^2 + a.1^2 + a.2.1^2 = 1
    unfold Electron.Direction at ha
    linarith
  obtain ⟨t,u,hc,hs,hz⟩ := hh.polar
  refine ⟨t - Real.pi/2,u,fun d => ?_⟩
  have h1 (x) : Z (quarter x) = Z x := rfl
  have h2 (x) : Y (tilt u x) = Y x := rfl
  rw [linear_apply,shifted_Z,quarter_X,h1,h2,shifted_Z,Real.sin_sub,Real.cos_sub,
    Real.cos_pi_div_two,Real.sin_pi_div_two]
  change Real.sin t * Real.cos u = a.2.2 at hc
  change Real.sin t * Real.sin u = a.1 at hs
  change Real.cos t = a.2.1 at hz
  rw [← hc,← hs,← hz]
  ring

theorem Uniform.marginal (h : Uniform p) {a : V3} (ha : Electron.Direction a) (k : ℕ) :
    sphere p (List.replicate k a) = unifMoment R k := by
  obtain ⟨t,u,ht⟩ := projection ha
  have h1 := unchanged (p:=p) (continuous_tilt u) (h.meridian u)
    (f:=fun x => Z (tilt t (quarter x)) ^ k)
    ((Z.continuous.comp ((continuous_tilt t).comp continuous_quarter)).pow k)
  have h2 := unchanged (p:=p) continuous_quarter h.axial
    (f:=fun x => Z (tilt t x) ^ k) ((Z.continuous.comp (continuous_tilt t)).pow k)
  have h3 := unchanged (p:=p) (continuous_tilt t) (h.meridian t)
    (f:=fun x => Z x ^ k) (Z.continuous.pow k)
  rw [sphere_power]
  simp_rw [ht]
  exact h1.trans (h2.trans (h3.trans (moments h.meridian h.axial k)))

end Mixed
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard
namespace Mixed
open XY.Square Rotations
variable {p : ProbabilityMeasure Direction}

theorem radial (a : V3) : ∃ (r : ℝ) (b : V3), Electron.Direction b ∧ a = r • b := by
  let d := a.1^2 + a.2.1^2 + a.2.2^2
  by_cases hz : d = 0
  · refine ⟨0,(0,0,1),by norm_num [Electron.Direction],?_⟩
    dsimp [d] at hz
    rw [zero_smul]
    ext <;> simp <;> nlinarith [sq_nonneg a.1,sq_nonneg a.2.1,sq_nonneg a.2.2]
  have hd : 0 < d := lt_of_le_of_ne (by unfold d; positivity) (Ne.symm hz)
  have hr := Real.sqrt_pos.mpr hd
  refine ⟨_,(Real.sqrt d)⁻¹ • a,?_,(smul_inv_smul₀ hr.ne' a).symm⟩
  simp only [Electron.Direction,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,
    inv_pow,← mul_add,Real.sq_sqrt hd.le]
  exact inv_mul_cancel₀ hz

theorem scale_linear (b : V3) (r : ℝ) : linear (r • b) = r • linear b := by
  ext d
  simp [linear_apply]
  ring

theorem sphere_radial (hp : Uniform p) {b : V3} (hb : Electron.Direction b) (r : ℝ) (k : ℕ) :
    sphere p (List.replicate k (r • b)) = r^k * unifMoment R k := by
  rw [← hp.marginal hb,sphere_power,sphere_power]
  simp only [scale_linear,ContinuousMap.smul_apply,smul_eq_mul,mul_pow,integral_const_mul]

theorem quantum_radial (s : Sample) {b : V3} (hb : Electron.Direction b) (r : ℝ) (k : ℕ) :
    quantum s (List.replicate k (r • b)) = (↑(r^k * s.M k : ℝ) : ℂ) := by
  have he : s.A (r • b) = (r:ℂ) • s.A b := by
    simpa [Sample.A,Electron.along] using along_linear s 0 b r
  have hh := s.spin.along_eq s.G hb k
  rw [identical,he,smul_pow,ev_smul,hh,Sample.M,Electron.moment,Electron.Mz_read,
    Electron.read_pow,Electron.read_ev _ _ s.gs.1]
  simp

theorem diagonal_of (hp : Uniform p) {s : ℕ → Sample}
    (hm : ∀ k, Tendsto (fun n => (s n).M k) atTop (𝓝 (unifMoment R k)))
    (k : ℕ) (a : V3) :
    Tendsto (fun n => quantum (s n) (List.replicate k a)) atTop
      (𝓝 (sphere p (List.replicate k a) : ℂ)) := by
  obtain ⟨r,b,hb,rfl⟩ := radial a
  simp_rw [sphere_radial hp hb,quantum_radial _ hb]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp ((hm k).const_mul _)

theorem diagonal_limit (hp : Uniform p) (hm : GlobalMoments) {s : ℕ → Sample} (hs : Strong s)
    (k : ℕ) (a : V3) :
    Tendsto (fun n => quantum (s n) (List.replicate k a)) atTop
      (𝓝 (sphere p (List.replicate k a) : ℂ)) :=
  diagonal_of hp (hm s hs) k a

end Mixed
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard
namespace Mixed
open XY.Square Rotations
variable {p : ProbabilityMeasure Direction}

theorem ordered_of (hp : Uniform p) {s : ℕ → Sample} (hs : Strong s)
    (hm : ∀ k, Tendsto (fun n => (s n).M k) atTop (𝓝 (unifMoment R k)))
    (w : List V3) :
    Tendsto (fun n => quantum (s n) w) atTop (𝓝 (sphere p w : ℂ)) := by
  let G (v : List V3) (n : ℕ) := quantum (s n) v - (sphere p v:ℂ)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  apply recover G _ _ _ w
  · intro u v h
    have he : G u - G v = fun n => quantum (s n) u - quantum (s n) v := by
      funext n
      simp [G,sphere_perm h]
    rw [he]
    exact commute_limit hs h
  · intro a b r v
    funext n
    simp only [G,quantum_linear,sphere_linear,Complex.ofReal_add,Complex.ofReal_mul,
      Pi.add_apply,Pi.smul_apply,Complex.real_smul]
    ring
  intro k a
  simpa only [sub_self] using (diagonal_of hp hm k a).sub_const
    (sphere p (List.replicate k a):ℂ)

theorem ordered_limit (hp : Uniform p) (hm : GlobalMoments) {s : ℕ → Sample} (hs : Strong s)
    (w : List V3) :
    Tendsto (fun n => quantum (s n) w) atTop (𝓝 (sphere p w : ℂ)) :=
  ordered_of hp hs (hm s hs) w

open Electron

def pseudo (s : Sample) (φ : s.Attractive) (w : List V3) :=
  ev φ.val ((w.map s.B).prod)

theorem pseudo_exact (s : Sample) (φ : s.Attractive) (w : List V3) :
    pseudo s φ w = quantum s w := by
  rw [pseudo,Electron.Square.transfer s.gs φ.2 s.ht s.hu,quantum]
  congr 1
  induction w with
  | nil => exact (shiba_gate s.G s.o).one
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,(shiba_gate _ _).act_mul,ih,cons]
    rw [Sample.B,shiba_along]

theorem pseudo_limit (hp : Uniform p) (hm : GlobalMoments) {s : ℕ → Sample} (hs : Strong s)
    (φ : ∀ n, (s n).Attractive) (w : List V3) :
    Tendsto (fun n => pseudo (s n) (φ n) w) atTop (𝓝 (sphere p w : ℂ)) := by
  simp_rw [pseudo_exact]
  exact ordered_limit hp hm hs w

end Mixed
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard
namespace Mixed
open XY.Square Rotations
variable {p : ProbabilityMeasure Direction}

theorem uniform_of_family (h : ∃ F, Rotations.SphereFamily F) (hs : ∃ ω, SymMin ω)
    (hr : 0 < R) : ∃ p, Uniform p := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨ω,hω⟩ := hs
  obtain ⟨p,hp⟩ := hF.law _ hω.checked
  obtain ⟨ht,hq⟩ := hF.direction_law hω.iso hp hr
  exact ⟨p,ht,hq⟩

end Mixed
end Hubbard
