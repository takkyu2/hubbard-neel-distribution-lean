module

public import Hubbard.Motion
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace

namespace Hubbard.Circuit
open Motion

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {Q K : ℝ}
    {𝒮 : Set (E →L[ℂ] E)} {φ : E →L[ℂ] F} {X : E}

def Admissible (𝒮 : Set (E →L[ℂ] E)) (W : List (E →L[ℂ] E)) : Prop :=
  ∀ A ∈ W, A ∈ 𝒮

/-- Growth after applying any finite word of generators, seen by a
fixed linear observation. -/
def Growth (𝒮 : Set (E →L[ℂ] E)) (φ : E →L[ℂ] F) (X : E) (Q K : ℝ) : Prop :=
  ∀ W, Admissible 𝒮 W → ‖φ (W.prod X)‖ ≤ Q*K^W.length*W.length.factorial

omit [CompleteSpace E] in
theorem Growth.apply (h : Growth 𝒮 φ X Q K) : ‖φ X‖ ≤ Q := by
  simpa using h [] (by simp [Admissible])

omit [CompleteSpace E] in
theorem Growth.replicate (h : Growth 𝒮 φ X Q K) {W : List (E →L[ℂ] E)}
    (hw : Admissible 𝒮 W) {A} (ha : A ∈ 𝒮) (n : ℕ) :
    ‖φ (W.prod ((A^n) X))‖ ≤ Q*K^(n+W.length)*(n+W.length).factorial := by
  have hg := h (W ++ List.replicate n A) (by
    intro B hb
    rcases List.mem_append.mp hb with h|h
    · exact hw _ h
    rw [(List.mem_replicate.mp h).2]
    exact ha)
  simpa only [List.prod_append,List.prod_replicate,List.length_append,List.length_replicate,
    mul_apply_eq_comp,Nat.add_comm W.length] using hg

theorem observe_series (φ : E →L[ℂ] F) (X : E) (W A : E →L[ℂ] E) (z : ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹*z^n) • φ (W ((A^n) X))) (φ (W (U A z X))) := by
  have hh := (((expSeries_hasSum_exp (𝕂:=ℂ) (z • A)).mapL
    (ContinuousLinearMap.apply ℂ E X)).mapL W).mapL φ
  simp only [expSeries_apply_eq,ContinuousLinearMap.apply_apply,
    smul_pow,map_smul,smul_smul] at hh
  exact hh

theorem Growth.update (h : Growth 𝒮 φ X Q K) {A} (ha : A ∈ 𝒮)
    (hk : 0 ≤ K) {z : ℂ} (hz : ‖z‖*K < 1) :
    Growth 𝒮 φ (U A z X) (Q/(1-‖z‖*K)) (K/(1-‖z‖*K)) := by
  intro W hw
  have hg := (hasSum_choose_mul_geometric_of_norm_lt_one W.length
    (by rwa [Real.norm_of_nonneg (by positivity)] : ‖‖z‖*K‖ < 1)).mul_left
    (Q*K^W.length*W.length.factorial)
  rw [show Q/(1-‖z‖*K)*(K/(1-‖z‖*K))^W.length*W.length.factorial =
      Q*K^W.length*W.length.factorial*(1/(1-‖z‖*K)^(W.length+1)) by
    have hp : 0 < 1-‖z‖*K := sub_pos.mpr hz
    rw [pow_succ,div_pow]; field_simp]
  apply (observe_series φ X W.prod A z).norm_le_of_bounded hg
  intro n
  rw [norm_smul,norm_mul,norm_inv,Complex.norm_natCast,norm_pow]
  refine (mul_le_mul_of_nonneg_left (h.replicate hw ha n) (by positivity)).trans_eq ?_
  rw [← Nat.add_choose_mul_factorial_mul_factorial,Nat.cast_mul,Nat.cast_mul,
    pow_add,mul_pow]
  have hn : 0 < (n.factorial:ℝ) := by positivity
  field_simp

def run (W : List (E →L[ℂ] E)) (z : ℂ) := (W.map (fun A => U A z)).prod

theorem Growth.run (h : Growth 𝒮 φ X Q K) {W : List (E →L[ℂ] E)}
    (hw : Admissible 𝒮 W) (hk : 0 ≤ K) {z : ℂ} (hz : W.length*‖z‖*K < 1) :
    Growth 𝒮 φ (Circuit.run W z X) (Q/(1-W.length*‖z‖*K)) (K/(1-W.length*‖z‖*K)) := by
  induction W with
  | nil => simpa [Circuit.run] using h
  | cons A W ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_mul] at hz ⊢
    have ha := hw A (List.mem_cons_self ..)
    have hv : W.length*‖z‖*K < 1 := by linarith [show 0 ≤ ‖z‖*K by positivity]
    have hd : 0 < 1-W.length*‖z‖*K := by linarith
    have he : ‖z‖*(K/(1-W.length*‖z‖*K)) < 1 := by
      rw [← mul_div_assoc,div_lt_one hd]
      linarith
    have hu := (ih (fun _ hh => hw _ (List.mem_cons_of_mem _ hh)) hv).update ha
      (by positivity) he
    have hr (c : ℝ) : c / (1-W.length*‖z‖*K) / (1-‖z‖*(K/(1-W.length*‖z‖*K))) =
        c/(1-(W.length*‖z‖*K+‖z‖*K)) := by
      have hj : 0 < 1-(W.length*‖z‖*K+‖z‖*K) := sub_pos.mpr hz
      have ht := sub_pos.mpr he
      field_simp
      ring
    rw [hr,hr] at hu
    simpa only [Circuit.run,List.map_cons,List.prod_cons,mul_apply_eq_comp] using hu

theorem Growth.bound (h : Growth 𝒮 φ X Q K) {W : List (E →L[ℂ] E)}
    (hw : Admissible 𝒮 W) (hk : 0 ≤ K) {z : ℂ} (hz : W.length*‖z‖*K ≤ 1/2) :
    ‖φ (Circuit.run W z X)‖ ≤ 2*Q := by
  have hq := (norm_nonneg _).trans h.apply
  apply (h.run hw hk (lt_of_le_of_lt hz (by norm_num))).apply.trans
  rw [div_le_iff₀ (by linarith : 0 < 1-W.length*‖z‖*K)]
  nlinarith [mul_le_mul_of_nonneg_left hz hq]

end Hubbard.Circuit
