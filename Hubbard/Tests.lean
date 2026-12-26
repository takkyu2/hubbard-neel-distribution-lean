module

public import Hubbard.Masks
public import Hubbard.Deficit

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

/-- Finite real superpositions of multiplicative observables of a common clock. -/
structure Test (X : Type) (m : ℕ) where
  I : Type
  fin : Fintype I
  coeff : I → ℝ
  mask : I → Schedule X m

attribute [instance] Test.fin

namespace Test

variable {m n : ℕ}

def read (F : Test X m) (f : Histories X m n) := ∑ i, F.coeff i * profile (F.mask i) f
def variation (F : Test X m) := ∑ i, |F.coeff i|

def unit (s : Schedule X m) : Test X m := ⟨Unit,inferInstance,fun _ => 1,fun _ => s⟩
def scale (x : ℝ) (F : Test X m) : Test X m :=
  ⟨F.I,F.fin,fun i => x * F.coeff i,F.mask⟩

def plus (F H : Test X m) : Test X m :=
  ⟨F.I ⊕ H.I,inferInstance,Sum.elim F.coeff H.coeff,Sum.elim F.mask H.mask⟩

def overlay (F H : Test X m) : Test X m :=
  ⟨F.I × H.I,inferInstance,fun i => F.coeff i.1 * H.coeff i.2,
    fun i => F.mask i.1 * H.mask i.2⟩

def follow (F : Test X m) (H : Test X n) : Test X (m+n) :=
  ⟨F.I × H.I,inferInstance,fun i => F.coeff i.1 * H.coeff i.2,
    fun i => Fin.append (F.mask i.1) (H.mask i.2)⟩

omit [Fintype X] in
theorem read_unit (s : Schedule X m) (f : Histories X m n) :
    (unit s).read f = profile s f := by
  unfold read unit
  dsimp only
  simp

omit [Fintype X] in
theorem read_scale (x : ℝ) (F : Test X m) (f : Histories X m n) :
    (F.scale x).read f = x * F.read f := by
  unfold read scale
  dsimp only
  simp [Finset.mul_sum,mul_assoc]

omit [Fintype X] in
theorem read_plus (F H : Test X m) (f : Histories X m n) :
    (F.plus H).read f = F.read f + H.read f := by
  unfold read plus
  dsimp only
  simp [Fintype.sum_sum_type]

omit [Fintype X] in
theorem read_overlay (F H : Test X m) (f : Histories X m n) :
    (F.overlay H).read f = F.read f * H.read f := by
  unfold read overlay
  dsimp only
  simp only [Fintype.sum_prod_type,profile_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [Fintype X] in
theorem var_unit (s : Schedule X m) : (unit s).variation = 1 := by
  unfold variation unit
  dsimp only
  simp

omit [Fintype X] in
theorem var_scale (x : ℝ) (F : Test X m) :
    (F.scale x).variation = |x| * F.variation := by
  unfold variation scale
  dsimp only
  simp [abs_mul,Finset.mul_sum]

omit [Fintype X] in
theorem var_plus (F H : Test X m) :
    (F.plus H).variation = F.variation + H.variation := by
  unfold variation plus
  dsimp only
  simp [Fintype.sum_sum_type]

omit [Fintype X] in
theorem var_overlay (F H : Test X m) :
    (F.overlay H).variation = F.variation * H.variation := by
  unfold variation overlay
  dsimp only
  simp only [Fintype.sum_prod_type,abs_mul,← Finset.mul_sum,← Finset.sum_mul]

omit [Fintype X] in
theorem var_follow (F : Test X m) (H : Test X n) :
    (F.follow H).variation = F.variation * H.variation := by
  unfold variation follow
  dsimp only
  simp only [Fintype.sum_prod_type,abs_mul,← Finset.mul_sum,← Finset.sum_mul]

def output (F : Test X m) (G : Lattice X) (t u e τ : ℝ) :=
  ∑ i, (F.coeff i : ℂ) • action G t u e (F.mask i) τ

variable (G : Lattice X) (t u e τ : ℝ)

theorem out_unit (s : Schedule X m) :
    (unit s).output G t u e τ = action G t u e s τ := by
  unfold output unit
  dsimp only
  simp

theorem out_scale (x : ℝ) (F : Test X m) :
    (F.scale x).output G t u e τ = (x:ℂ) • F.output G t u e τ := by
  unfold output scale
  dsimp only
  simp only [Finset.smul_sum,Complex.ofReal_mul,smul_smul]

theorem out_plus (F H : Test X m) :
    (F.plus H).output G t u e τ = F.output G t u e τ + H.output G t u e τ := by
  unfold output plus
  dsimp only
  simp [Fintype.sum_sum_type]

theorem out_follow (F : Test X m) (H : Test X n) :
    (F.follow H).output G t u e τ = F.output G t u e τ * H.output G t u e τ := by
  have ha (b : Schedule X m) (c : Schedule X n) :
      action G t u e (Fin.append b c) τ = action G t u e b τ * action G t u e c τ := by
    rw [action,List.ofFn_add,List.prod_append]
    simp only [show (Fin.castLE (Nat.le_add_right m n)) = Fin.castAdd n from rfl,
      Fin.append_left,Fin.append_right,action]
  unfold output follow
  dsimp only
  rw [Finset.sum_mul]
  simp only [Fintype.sum_prod_type,ha,Complex.ofReal_mul,Finset.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (F.coeff i:ℂ)]

theorem eval_paths (F : Test X m) (n : ℕ) :
    paths (plan G t u e m n τ) (fun f => F.read f) =
      ∑ i, (F.coeff i:ℂ) • paths (plan G t u e m n τ) (fun f => profile (F.mask i) f) := by
  simp only [paths,read,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.sum_smul,Finset.smul_sum,smul_smul]
  exact Finset.sum_comm

theorem eval_limit (hu : 0 ≤ u) (ht : 0 ≤ τ) (F : Test X m) :
    Tendsto (fun n => paths (plan G t u e m n τ) (fun f => F.read f))
      atTop (𝓝 (F.output G t u e τ)) := by
  simp only [eval_paths,output]
  exact tendsto_finsetSum _ fun i _ => (schedule_limit G t u e hu ht (F.mask i)).const_smul _

theorem polar (hu : 0 ≤ u) (ht : 0 ≤ τ) (hg : (generator G t u e).PosSemidef)
    (ψ : Ket X) (F : Test X m) (a : ℝ) :
    2*a*(ev ψ (F.output G t u e τ)).im ≤
      2 * ((m * τ) * (ev ψ (generator G t u e)).re) +
      a^2 * (ev (polarL ψ) ((F.overlay F).output G t u e τ)).re := by
  let H := Flow.U (-generator G t u e) (m * τ)
  have h := plan_limit G t u e hu ht m
  have hp := Complex.continuous_re.continuousAt.tendsto.comp
    (((continuous_ev_right ψ).tendsto H).comp h)
  have he := mul_le_of_le_one_left (mass_nonneg ψ)
    (contraction_time hg (show 0 ≤ (m:ℝ) * τ by positivity))
  have hf := Complex.continuous_im.continuousAt.tendsto.comp
    (((continuous_ev_right ψ).tendsto _).comp (eval_limit G t u e τ hu ht F))
  have hq := Complex.continuous_re.continuousAt.tendsto.comp
    (((continuous_ev_right (polarL ψ)).tendsto _).comp (eval_limit G t u e τ hu ht (F.overlay F)))
  refine le_trans (b:=2 * (‖H‖ * mass ψ - (ev ψ H).re) +
      a^2 * (ev (polarL ψ) ((F.overlay F).output G t u e τ)).re) ?_
    (add_le_add_left (mul_le_mul_of_nonneg_left
      ((sub_le_sub he (le_refl _)).trans (tangent_energy ψ hg _)) (by norm_num)) _)
  apply le_of_tendsto_of_tendsto' (hf.const_mul (2*a))
    ((((h.norm.mul_const (mass ψ)).sub hp).const_mul 2).add (hq.const_mul (a^2)))
  intro n
  simpa only [Function.comp_apply,read_overlay,Complex.ofReal_mul,sq] using
    deficit ψ (plan G t u e m n τ) (fun f => F.read f) a

theorem variance (hu : 0 ≤ u) (ht : 0 ≤ τ) (hg : (generator G t u e).PosSemidef)
    (ψ : Ket X) (F : Test X m) {C : ℝ} (hc : 0 < C)
    (hv : (ev (polarL ψ) ((F.overlay F).output G t u e τ)).re ≤ C) :
    (ev ψ (F.output G t u e τ)).im ^ 2 ≤ 2*((m * τ) * (ev ψ (generator G t u e)).re)*C :=
  quadratic_form hc fun a => (polar G t u e τ hu ht hg ψ F a).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hv (sq_nonneg a)))

end Test
end Record
end Hubbard.Electron
