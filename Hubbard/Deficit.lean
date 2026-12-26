module

public import Hubbard.Records
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Hubbard.Reflection

variable {ι : Type} [Fintype ι]

/-- Affine change on just one of the two legs. The square on the
right is tested against a single positive polar part. -/
theorem affine (X T : Mat ι) (a f : ℝ) :
    2 * (Xᴴ * (T * X * Tᴴ)).trace.re +
      2*a*(f * (Xᴴ * (T * X * Tᴴ)).trace.im) ≤
      (leftMod X * (T * leftMod X * Tᴴ)).trace.re +
      (rightMod X * (T * rightMod X * Tᴴ)).trace.re +
      a^2 * (f^2 * (leftMod X * (T * leftMod X * Tᴴ)).trace.re) := by
  let z : ℂ := 1 - Complex.I * (a:ℂ) * (f:ℂ)
  have hz : star z * z = 1 + ((a:ℂ) * (f:ℂ))^2 := by
    simp only [z,Complex.star_def,map_mul,map_one,map_sub,Complex.conj_I,Complex.conj_ofReal]
    linear_combination -(a:ℂ)^2*(f:ℂ)^2*Complex.I_sq
  have h := block_bound X X (z • T) T
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    hz,Matrix.trace_smul,smul_eq_mul] at h
  simp only [z,sq,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im] at h
  linarith only [h]

variable {J : Type} [Fintype J]

theorem affine_sum (X : Mat ι) (T : J → Mat ι) (f : J → ℝ) (a : ℝ) :
    2 * (Xᴴ * transfer T (fun _ => 1) X).trace.re +
      2*a*(Xᴴ * transfer T (fun j => f j) X).trace.im ≤
      ((leftMod X)ᴴ * transfer T (fun _ => 1) (leftMod X)).trace.re +
      ((rightMod X)ᴴ * transfer T (fun _ => 1) (rightMod X)).trace.re +
      a^2 * ((leftMod X)ᴴ * transfer T (fun j => (f j : ℂ)^2) (leftMod X)).trace.re := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => affine X (T j) a (f j))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  simp only [transfer_matrix]
  simp only [(left_psd _).isHermitian.eq,(right_psd _).isHermitian.eq,
    one_mul,Complex.re_sum,Complex.im_sum,← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,add_zero]
  exact h

end Hubbard.Reflection

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

variable {J : Type} [Fintype J]

def polarL (ψ : Ket X) : Ket X := ket (leftMod (coeff ψ))
def polarR (ψ : Ket X) : Ket X := ket (rightMod (coeff ψ))

theorem polarL_mass (ψ : Ket X) : mass (polarL ψ) = mass ψ := by
  simp only [polarL,← hs_mass,coeff_ket,left_hs]

theorem polarR_mass (ψ : Ket X) : mass (polarR ψ) = mass ψ := by
  simp only [polarR,← hs_mass,coeff_ket,right_hs]

theorem paths_ev (ψ : Ket X) (T : J → Op X) (w : J → ℂ) :
    ((coeff ψ)ᴴ * Reflection.transfer T w (coeff ψ)).trace = ev ψ (paths T w) := by
  rw [← paths_apply,coeff_inner]
  rfl

theorem affine_paths (ψ : Ket X) (T : J → Op X) (f : J → ℝ) (a : ℝ) :
    2 * (ev ψ (plain T)).re + 2*a*(ev ψ (paths T (fun j => f j))).im ≤
      (ev (polarL ψ) (plain T)).re + (ev (polarR ψ) (plain T)).re +
      a^2 * (ev (polarL ψ) (paths T (fun j => (f j:ℂ)^2))).re := by
  simp only [plain,← paths_ev,polarL,polarR,coeff_ket]
  exact affine_sum (coeff ψ) T f a

theorem deficit (ψ : Ket X) (T : J → Op X) (f : J → ℝ) (a : ℝ) :
    2*a*(ev ψ (paths T (fun j => f j))).im ≤
      2 * (‖plain T‖ * mass ψ - (ev ψ (plain T)).re) +
      a^2 * (ev (polarL ψ) (paths T (fun j => (f j:ℂ)^2))).re := by
  have h (φ : Ket X) (hm : mass φ = mass ψ) :=
    (Complex.re_le_norm _).trans ((Bound.expectation φ (plain T)).trans_eq (by rw [hm] : _ = ‖plain T‖ * mass ψ))
  linarith only [affine_paths ψ T f a,h _ (polarL_mass ψ),h _ (polarR_mass ψ)]

theorem tangent {A : Operator X} (ha : IsSelfAdjoint A) : A + 1 ≤ exp A := by
  have h := (cfc_le_iff (fun x : ℝ => id x + 1) Real.exp A).mpr
    (fun x _ => Real.add_one_le_exp x)
  rwa [cfc_add A id (fun _ => (1:ℝ)),cfc_id ℝ A ha,cfc_const (1:ℝ) A ha,
    map_one,CFC.real_exp_eq_normedSpace_exp ha] at h

theorem tangent_energy (ψ : Ket X) {A : Operator X} (ha : A.PosSemidef) (τ : ℝ) :
    mass ψ - (ev ψ (Flow.U (-A) τ)).re ≤ τ * (ev ψ A).re := by
  have hsa : IsSelfAdjoint (τ • (-A)) := IsSelfAdjoint.smul (show IsSelfAdjoint τ by exact star_trivial τ) ha.isHermitian.isSelfAdjoint.neg
  have h : 0 ≤ (ev ψ (exp (τ • (-A)) - (τ • (-A) + 1))).re :=
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (tangent hsa))).re_dotProduct_nonneg _
  have hneg : ev ψ (-A) = -ev ψ A := by rw [← neg_one_smul ℂ A,ev_smul,neg_one_mul]
  rw [ev_sub,ev_add,← Complex.coe_smul,ev_smul,hneg,ev_one,Complex.sub_re,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.ofReal_re] at h
  rw [Flow.U,← Complex.coe_smul]
  linarith only [h]

theorem continuous_ev_right (ψ : Ket X) : Continuous (ev ψ) := by
  unfold ev
  fun_prop

variable (G : Lattice X) (t u e : ℝ) {τ : ℝ}

def weighted (f : ∀ n, (Fin n → Mark X) → ℝ) (τ : ℝ) (k n : ℕ) :=
  paths (law G t u e τ n) (fun j => (f n j:ℂ)^k)

/-- A form estimate in which the tested second moment need not converge
in norm. It only has to be bounded above on the left polar state. -/
theorem form_of_records (hu : 0 ≤ u) (ht : 0 ≤ τ) (hg : (generator G t u e).PosSemidef)
    (ψ : Ket X) (f : ∀ n, (Fin n → Mark X) → ℝ) {v C : ℝ}
    (hf : Tendsto (fun n => (ev ψ (weighted G t u e f τ 1 n)).im) atTop (𝓝 v))
    (h2 : ∀ᶠ n in atTop, (ev (polarL ψ) (weighted G t u e f τ 2 n)).re ≤ C)
    (a : ℝ) :
    2*a*v ≤ 2 * (τ * (ev ψ (generator G t u e)).re) + a^2*C := by
  let H := Flow.U (-generator G t u e) τ
  have h := law_limit G t u e hu ht
  have hp := (Complex.continuous_re.continuousAt.tendsto.comp
    (((continuous_ev_right ψ).tendsto H).comp h))
  have he := (mul_le_of_le_one_left (mass_nonneg ψ) (contraction_time hg ht))
  refine le_trans (b:=2 * (‖H‖ * mass ψ - (ev ψ H).re) + a^2*C) ?_
    (add_le_add_left (mul_le_mul_of_nonneg_left
      ((sub_le_sub he (le_refl _)).trans (tangent_energy ψ hg τ)) (by norm_num)) _)
  apply le_of_tendsto_of_tendsto (hf.const_mul (2*a))
    ((((h.norm.mul_const (mass ψ)).sub hp).const_mul 2).add_const (a^2*C))
  filter_upwards [h2] with n hn
  simp only [weighted,pow_one]
  exact (deficit ψ _ (f n) a).trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hn (sq_nonneg _)))

theorem quadratic_form {x e C : ℝ} (hc : 0 < C)
    (h : ∀ a : ℝ, 2*a*x ≤ 2*e + a^2*C) : x^2 ≤ 2*e*C := by
  have hb := h (x/C)
  field_simp at hb
  linarith only [hb]

theorem variance_bound (hu : 0 ≤ u) (ht : 0 ≤ τ) (hg : (generator G t u e).PosSemidef)
    (ψ : Ket X) (f : ∀ n, (Fin n → Mark X) → ℝ) {v C : ℝ} (hc : 0 ≤ C)
    (hf : Tendsto (fun n => (ev ψ (weighted G t u e f τ 1 n)).im) atTop (𝓝 v))
    (h2 : ∀ r > C, ∀ᶠ n in atTop, (ev (polarL ψ) (weighted G t u e f τ 2 n)).re ≤ r) :
    v^2 ≤ 2*(τ * (ev ψ (generator G t u e)).re)*C := by
  apply ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi C) tendsto_id).const_mul
    (2*(τ * (ev ψ (generator G t u e)).re)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact quadratic_form (lt_of_le_of_lt hc hr) (form_of_records G t u e hu ht hg ψ f hf (h2 r hr))

theorem variance_limit (hu : 0 ≤ u) (ht : 0 ≤ τ) (hg : (generator G t u e).PosSemidef)
    (ψ : Ket X) (f : ∀ n, (Fin n → Mark X) → ℝ) {S Q : Operator X} {C : ℝ} (hc : 0 ≤ C)
    (hS : Tendsto (weighted G t u e f τ 1) atTop (𝓝 S))
    (hQ : Tendsto (weighted G t u e f τ 2) atTop (𝓝 Q))
    (hq : (ev (polarL ψ) Q).re ≤ C) :
    (ev ψ S).im ^ 2 ≤ 2*(τ * (ev ψ (generator G t u e)).re)*C := by
  refine variance_bound G t u e hu ht hg ψ f hc
    (Complex.continuous_im.continuousAt.tendsto.comp (((continuous_ev_right ψ).tendsto S).comp hS)) ?_
  intro r hr
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (((continuous_ev_right (polarL ψ)).tendsto Q).comp hQ)
  filter_upwards [h.eventually (gt_mem_nhds (hq.trans_lt hr))] with n hn
  exact le_of_lt hn

theorem bounded_records (hu : 0 ≤ u) (ht : 0 ≤ τ) (hg : (generator G t u e).PosSemidef)
    (ψ : Ket X) (f : ∀ n, (Fin n → Mark X) → ℝ) {C v : ℝ}
    (hc : ∀ n j, |f n j| ≤ C)
    (hf : Tendsto (fun n => (ev ψ (weighted G t u e f τ 1 n)).im) atTop (𝓝 v)) :
    v^2 ≤ 2*(τ * (ev ψ (generator G t u e)).re)*(C^2 * mass ψ) := by
  refine variance_bound G t u e hu ht hg ψ f (mul_nonneg (sq_nonneg _) (mass_nonneg _)) hf ?_
  intro r hr
  have h := law_limit G t u e hu ht
  have hl := ((h.norm.mul_const (mass ψ)).const_mul (C^2))
  have hlt : C^2 * (‖Flow.U (-generator G t u e) τ‖ * mass ψ) < r :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (mass_nonneg _)
      (contraction_time hg ht)) (sq_nonneg _)) hr
  filter_upwards [hl.eventually (gt_mem_nhds hlt)] with n hn
  have hw : Through (Reflection.transfer (law G t u e τ n) (fun j => (f n j:ℂ)^2))
      (C^2 * ‖plain (law G t u e τ n)‖) := by
    intro A B
    rw [transfer_matrix,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)) ?_
    have hh := total_variation _ (paths_through (law G t u e τ n) (fun _ => 1)) A B
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    gcongr
    exact hc n j
  have hv := (Complex.re_le_norm _).trans (Bound.expectation (polarL ψ) (weighted G t u e f τ 2 n))
  rw [polarL_mass] at hv
  refine hv.trans ((mul_le_mul_of_nonneg_right (norm_of_through (by positivity) hw)
    (mass_nonneg _)).trans ?_)
  rw [mul_assoc]
  exact le_of_lt hn

end Record
end Hubbard.Electron
