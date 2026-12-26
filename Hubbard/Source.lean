module

public import Hubbard.Canonical
public import XXZ.Gaussian

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square
namespace Infrared

variable {L : ℕ}
local notation "X" => Site L
local notation "N" => XY.volume L

def val {M : Type} [Fintype M] (ψ : Wave M) (f : Config M → ℝ) :=
  ∑ σ, ‖ψ σ‖^2 * f σ

def Z (σ : Config X) (i : X) := Torus.sign i * ((if σ i then 1 else 0)-1/2)

def diff (a : Bool) (b : X → ℝ) (σ : Config X) :=
  ∑ i, b i * (Z σ i - Z σ (i + project L (step a)))

def excess (ψ : Wave X) := Torus.heisForm ψ - Torus.heisMinimum L * N * mass ψ

theorem Z_abs (σ : Config X) (i : X) : |Z σ i| = 1/2 := by
  rw [Z,abs_mul,Torus.sign_abs]
  cases σ i <;> norm_num

theorem mean_Z (ψ : Wave X) (i : X) :
    val ψ (fun σ => Z σ i) = Torus.sign i * Mirror.qz (Torus.switch ψ) i := by
  have he (τ : Wave X) :
      Mirror.qz τ i = val τ (fun σ => (if σ i then 1 else 0)-1/2) := by
    rw [Mirror.qz,spinZ,ev,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,number_action]
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    cases h : σ i <;> simp [h,Complex.mul_re] <;> ring
  rw [he]
  simp only [val,Z,Torus.switch,phased,norm_mul,wavePhase_norm _ Torus.sign_norm,
    one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem val_diff (a : Bool) (ψ : Wave X) (b : X → ℝ) :
    val ψ (diff a b) = ∑ i, b i *
      (val ψ (fun σ => Z σ i) - val ψ (fun σ => Z σ (i+project L (step a)))) := by
  simp only [val,diff,Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

theorem source_unit (h : Even (L+3)) (a : Bool) (b : X → ℝ) {ψ : Wave X}
    (hn : mass ψ = 1) :
    val ψ (diff a b) ≤ excess ψ + (∑ i, (b i)^2)/2 := by
  let τ := Torus.switch ψ
  let E := Mirror.fee (1/2) 1 τ
  let F (c : Bool) := ∑ i, E i (i+project L (step c))
  have hh : F a ≤ Mirror.total (Mirror.fee (1/2) 1) τ := by
    refine Finset.single_le_sum (f:=F) (fun c _ => ?_) (Finset.mem_univ a)
    refine Finset.sum_nonneg fun i _ => ?_
    unfold E Mirror.fee
    positivity
  have hg := Mirror.gaussian (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1)
    h ((Torus.switch_mass ψ).trans hn)
  rw [mul_one] at hg
  have hf : F a ≤ excess ψ := by
    rw [excess,Torus.box_gauge h,hn,(Torus.heis_ground h).choose_spec.2.2]
    unfold τ at hh
    linarith only [hh,hg]
  have hi (i : X) : b i * (val ψ (fun σ => Z σ i) -
      val ψ (fun σ => Z σ (i+project L (step a)))) ≤
        E i (i+project L (step a)) + (b i)^2/2 := by
    rw [mean_Z,mean_Z,Torus.sign_step h]
    have hs : (Torus.sign i)^2 = 1 := by rw [sq, Torus.sign_sq]
    let j := i+project L (step a)
    have hx := sq_nonneg (b i * Torus.sign i - (Mirror.qz τ i + Mirror.qz τ j))
    rw [sub_sq,mul_pow,hs] at hx
    change b i * (Torus.sign i * Mirror.qz τ i - -Torus.sign i * Mirror.qz τ j) ≤
      E i j + _
    unfold E Mirror.fee
    linarith only [hx,sq_nonneg (Mirror.px τ i - Mirror.px τ j)]
  rw [val_diff]
  have hb := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i
  rw [Finset.sum_add_distrib,← Finset.sum_div] at hb
  exact hb.trans (add_le_add_left hf _)

theorem val_scale {M : Type} [Fintype M] (ψ : Wave M) (z : ℂ) (f : Config M → ℝ) :
    val (z • ψ) f = ‖z‖^2 * val ψ f := by
  simp only [val,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum,mul_assoc]

theorem source (h : Even (L+3)) (a : Bool) (b : X → ℝ) (ψ : Wave X) :
    val ψ (diff a b) ≤ excess ψ + mass ψ * ((∑ i, (b i)^2)/2) := by
  by_cases hz : ψ = 0
  · subst ψ
    simp [val,excess,Electron.mass_zero_wave,Torus.heisForm,ev]
  obtain ⟨z,hz⟩ := normalize_wave ψ (Electron.mass_pos hz)
  have hh := mul_le_mul_of_nonneg_right (source_unit h a b hz) (mass_nonneg ψ)
  rw [mass_smul] at hz
  rw [val_scale,excess,mass_smul,hz,Torus.heisForm,ev_scale,Complex.smul_re,smul_eq_mul,
    mul_right_comm _ _ (mass ψ),hz,one_mul,add_mul,sub_mul,
    mul_right_comm (‖z‖^2) _ (mass ψ),hz,one_mul] at hh
  rw [excess,Torus.heisForm]
  linarith only [hh]

end Infrared
end Hubbard
