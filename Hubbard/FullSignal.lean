module

public import Hubbard.SignalShort

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Record
namespace Canonical
open Record.Branch.Exterior
variable {p α δ : ℝ}

structure Band (H M b : ℕ) (A t h x p α δ : ℝ) : Prop where
  sites : 2*(M+1:ℝ) ≤ x^p
  overlap : (b:ℝ) ≤ x^p
  length : (H:ℝ) ≤ x^α
  pos : 0 ≤ A
  size : A ≤ Real.exp (δ*x)
  ratio : 0 < t
  upper : t ≤ 1
  lo : Real.exp (-(2*x)) ≤ h
  hi : h ≤ Real.exp (-(x/25))

def latency (x r : ℝ) :=
  if Real.exp (-(Real.log x)^3) ≤ r then x^(-(1:ℝ)/3) else Real.exp (-(Real.log x)^2) / r^2

theorem latency_bounds {x r : ℝ} (hx : 1 ≤ x) (hr : 0 < r) (hr' : r ≤ 1) :
    0 < latency x r ∧ latency x r ≤ 1 / r^2 := by
  have h₀ : 0 < x := by linarith
  unfold latency
  split
  · exact ⟨by positivity,(Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)).trans
      ((one_le_div (by positivity)).mpr (pow_le_one₀ hr.le hr'))⟩
  exact ⟨by positivity,div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
    (sq_nonneg _)⟩

theorem phase_eventually (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, x^((-86:ℝ)/100) * x^((109:ℝ)/100) ≤ δ*x := by
  filter_upwards [Cube.Rates.power_eventually (p:=2) (α:=(23:ℝ)/100)
    le_rfl (by norm_num) hd, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with x h hl hx
  rw [← Real.rpow_add hx,show (-86:ℝ)/100 + 109/100 = 23/100 by norm_num]
  exact le_trans (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (show 1 ≤ 2*Real.log x by linarith))) h

theorem all_axes (k : ℕ) (hp : 2 ≤ p) (hα : 0 ≤ α) (ha : α < 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {L l M b m : ℕ} {A t u h : ℝ} (he : Even (L+3)), 0 < u →
      Band l M b A (t/u) h x p α δ →
      ∀ {ψ : Ket (Site L)}, Ground (squareBox he) (spinOrder _) t u ψ →
      ∀ Q ∈ portfolio he k l M b m A x,
      Bound (spinOrder _) Q (offset (squareBox he) (spinOrder _) t u
        (energy (squareBox he) (spinOrder _) t u ψ)) h
        (m*h^2*Real.exp (71*δ*x)) (latency x (t/u)/u) := by
  filter_upwards [common_axis k hp ha hd hd',deep_family hp hα ha (show 0 < 2*δ by positivity),
    phase_eventually hd,eventually_gt_atTop 0] with x mid deep phase hx
  intro L l M b m A t u h he hu w ψ hg Q hQ
  unfold latency
  split
  next hr =>
    exact mid he hu ⟨w.sites,w.overlap,w.length,w.pos,w.size,hr,w.upper,w.lo,w.hi⟩ hg Q hQ
  next hr =>
    obtain ⟨I,f,Z,V,θ,ϕ,rfl,hv,hp',hm,rfl⟩ := hQ
    refine Bound.change ?_ (rotateSpin_gate _ θ ϕ) (rotate_total _ θ ϕ) (rotate_offset ..)
    intro v hv' hn
    rw [offset_unit _ _ _ _ _ hn,Finset.smul_sum]
    have hw := w.ratio
    have hρ : (Real.log x)^3 ≤ -Real.log (t/u) := by
      have h₁ := Real.log_le_log hw (le_of_not_ge hr)
      rw [Real.log_exp] at h₁
      linarith
    have heq : Real.exp (- -Real.log (t/u)) = t/u := by rw [neg_neg,Real.exp_log hw]
    have hsize : (M:ℝ) ≤ x^p := by linarith [w.sites,Nat.cast_nonneg (α:=ℝ) M]
    have hh : h ≤ Real.exp (-(2*(2*δ)*x)) := by
      refine w.hi.trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have hz : A * Real.exp (x^((-86:ℝ)/100) * x^((109:ℝ)/100)) ≤ Real.exp (2*δ*x) := by
      refine (mul_le_mul_of_nonneg_right w.size (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith
    have hsig i := short_family (by positivity) (hv i)
    have g := Cube.Rates.normalize hu hg
    rw [← heq] at g
    have h₀ := deep hρ w.lo hh hsize w.overlap w.length hm hp'
      (fun i => (hsig i).1.raise hz) (fun i => (hsig i).2) g hv' hn
    rw [heq,Cube.Rates.energy_units _ _ _ hu,Cube.Rates.energy_units _ _ _ hu] at h₀
    refine h₀.trans (add_le_add ?_ (le_of_eq ?_))
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    ring

theorem full_form (k : ℕ) (hp : 2 ≤ p) (hα : 0 ≤ α) (ha : α < 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {L l M b m : ℕ} {A t u h : ℝ} (he : Even (L+3)), 0 < u →
      Band l M b A (t/u) h x p α δ →
      ∀ {ψ : Ket (Site L)}, Ground (squareBox he) (spinOrder _) t u ψ →
      ∀ Q ∈ closedConvexHull ℝ (portfolio he k l M b m A x),
      ∀ {ρ : Operator (Site L)}, MatrixState (spinOrder _) ρ →
        h * |value ρ Q| ≤ (m*h^2*Real.exp (71*δ*x))*ρ.trace.re +
          latency x (t/u)/u * (value ρ (H (squareBox he) (spinOrder _) t u)
            - energy (squareBox he) (spinOrder _) t u ψ * ρ.trace.re) := by
  filter_upwards [all_axes k hp hα ha hd hd'] with x hw
  intro L l M b m A t u h he hu w ψ hg Q hQ ρ hρ
  have hh := (Real.exp_pos _).le.trans w.lo
  rw [← offset_trace]
  refine through_hull hh ?_ hQ
  intro F hF
  exact Bound.positive (hw he hu w hg F hF) hh hρ


end Canonical
end Hubbard.Electron
