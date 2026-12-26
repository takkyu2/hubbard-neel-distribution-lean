module

public import Hubbard.Radius
public import Hubbard.Window
public import XXZ.Marginal
public import XXZ.SphereModel

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

namespace ZWindow

variable {F : Finset Cell} {ω : State}

def bits (σ : Config F) (i : F) : ℝ := if σ i then 1 else 0

def value (σ : Config F) (i : F) : ℝ := stagger i.val * (bits σ i - 1/2)

def V (F : Finset Cell) (σ : Config F) : ℝ := (∑ i, value σ i) / F.card

def read (ω : State) (F : Finset Cell) (g : Config F → ℝ) :=
  Diag.mean (pull (inPatch F) ω) g

def moment (ω : State) (F : Finset Cell) (k : ℕ) : ℝ :=
  read ω F (fun σ => V F σ ^ k)

def law (h : Local ω) (F : Finset Cell) : Law (Config F) :=
  Law.ofWeights _ (Diag.nonneg (h.valid.rep (inPatch F))) (Diag.mass_one (h _ (inPatch F)))

theorem law_eq (h : Local ω) (g : Config F → ℝ) : (law h F).E g = read ω F g := rfl

theorem continuous_read (F : Finset Cell) (g : Config F → ℝ) :
    Continuous fun ω => read ω F g := by
  unfold read Diag.mean Diag.prob Diag.entry pull
  fun_prop

theorem continuous_moment (F : Finset Cell) (k : ℕ) : Continuous fun ω => moment ω F k :=
  continuous_read F _

theorem value_abs (σ : Config F) (i : F) : |value σ i| = 1/2 := by
  rw [value,abs_mul,stagger_abs,one_mul,bits]
  cases σ i <;> norm_num

theorem V_abs (σ : Config F) : |V F σ| ≤ 1/2 := by
  by_cases h : F.Nonempty
  · have : Nonempty F := h.to_subtype
    have he := (Law.uniform F).abs_bound (f := value σ) (fun i => (value_abs σ i).le)
    change |Window.avg (value σ)| ≤ 1/2 at he
    simpa only [V,Window.avg_eq,Fintype.card_coe] using he
  simp [V,Finset.not_nonempty_iff_eq_empty.mp h]

theorem read_const (h : Local ω) (F : Finset Cell) (c : ℝ) :
    read ω F (fun _ => c) = c := (law h F).const c

theorem read_bit (h : Local ω) (i : F) :
    read ω F (fun σ => bits σ i) = (corr ω i.val i.val).re :=
  Diag.mean_num (h.valid.rep (inPatch F)) i

theorem read_bits (h : Local ω) (i j : F) :
    read ω F (fun σ => bits σ i * bits σ j) = joint ω i.val j.val := by
  have he (σ : Config F) : bits σ i * bits σ j =
      if σ i = true ∧ σ j = true then (1:ℝ) else 0 := by
    unfold bits
    cases σ i <;> cases σ j <;> simp
  simp_rw [he]
  exact Diag.mean_joint (h.valid.rep (inPatch F)) i j

theorem read_pair (h : Local ω) (i j : F) :
    read ω F (fun σ => value σ i * value σ j) = checkerCorr ω i.val j.val := by
  have he (σ : Config F) : value σ i * value σ j = stagger i.val * stagger j.val *
      (bits σ i * bits σ j - (1/2)*(bits σ i+bits σ j) + 1/4) := by unfold value; ring
  simp_rw [he]
  rw [← law_eq h,Law.mul,Law.add,Law.const,Law.sub,Law.mul,Law.add,
    law_eq,law_eq,law_eq,read_bit h,read_bit h,read_bits h,checkerCorr]
  ring

theorem read_value (h : Local ω) (i : F) :
    read ω F (fun σ => value σ i) = stagger i.val * ((corr ω i.val i.val).re - 1/2) := by
  simp only [value,← law_eq h,Law.mul,Law.sub,Law.const]
  rw [law_eq,read_bit h]

theorem read_avg (h : Local ω) {r : ℝ} (hF : F.Nonempty)
    (he : ∀ x : Cell, stagger x * ((corr ω x x).re - 1/2) = r) : read ω F (V F) = r := by
  have hi (i : F) : read ω F (fun σ => value σ i) = r := (read_value h i).trans (he _)
  simp only [read,V,Diag.mean,← mul_div_assoc,← Finset.sum_div,Finset.mul_sum] at hi ⊢
  rw [Finset.sum_comm]
  simp only [hi,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hF.card_pos.ne_zero)

theorem second (h : Local ω) (F : Finset Cell) : moment ω F 2 = checkerWindow ω F := by
  have hi (i j : F) := read_pair h i j
  simp only [moment,read,V,Diag.mean,checkerWindow,div_pow,sq (∑ i : F, _),
    ← mul_div_assoc,← Finset.sum_div,Finset.sum_mul,Finset.mul_sum] at hi ⊢
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_comm (value _ j) (value _ i)]
  exact hi i j

end ZWindow
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

namespace ZWindow

section
variable {ω : State} {r : ℝ}

theorem deviation (h : Local ω) (F : Finset Cell) (hF : F.Nonempty)
    (he : ∀ x : Cell, stagger x * ((corr ω x x).re - 1/2) = r) (k : ℕ) :
    (moment ω F k - r^k)^2 ≤ (k:ℝ)^2 * (moment ω F 2 - r^2) := by
  let ρ := law h F
  have hm : ρ.E (V F) = r := read_avg h hF he
  have hv (σ : Config F) : |V F σ| ≤ 1 := (V_abs σ).trans (by norm_num)
  have hr : |r| ≤ 1 := hm ▸ ρ.abs_bound hv
  have hp := ρ.power_deviation (V F) (fun _ => r) hv (fun _ => hr) k
  have hg : ρ.E (fun i => V F i * r) = ρ.E (fun _ => r^2) := by
    rw [Law.mul_right,hm,Law.const,sq]
  rw [ρ.deviation _ _ hg,ρ.const,ρ.const] at hp
  exact hp
end

instance directionCompact : CompactSpace Direction := by
  apply (isCompact_iff_compactSpace (s := {p : ℂ × ℝ | ‖p.1‖^2 + p.2^2 = 1})).mp
  apply ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℝ) 1)).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  intro p hp
  change ‖p.1‖^2 + p.2^2 = 1 at hp
  simp only [Set.mem_prod,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le]
  exact ⟨by nlinarith [sq_nonneg p.2],by nlinarith [sq_nonneg ‖p.1‖],
    by nlinarith [sq_nonneg ‖p.1‖]⟩

variable {Φ : Direction → State}
  (hc : Continuous Φ) (p : ProbabilityMeasure Direction)

include hc in
theorem mix_read (F : Finset Cell) (g : Config F → ℝ) :
    read (neelMixture Φ p) F g = ∫ d, read (Φ d) F g ∂(p : Measure Direction) := by
  have hi (w : Word Cell) : Integrable (fun d => Φ d w) (p : Measure Direction) :=
    ((continuous_apply w).comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr (w : Word Cell) : (neelMixture Φ p w).re =
      ∫ d, (Φ d w).re ∂(p : Measure Direction) :=
    (Complex.reCLM.integral_comp_comm (hi w)).symm
  have hv (σ : Config F) : Integrable (fun d => Diag.prob (pull (inPatch F) (Φ d)) σ * g σ)
      (p : Measure Direction) := by
    unfold Diag.prob Diag.entry pull
    exact (Complex.reCLM.integrable_comp (hi _)).mul_const _
  unfold read Diag.mean
  rw [integral_finsetSum _ (fun i _ => hv i)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_mul_const,Diag.prob,Diag.entry,pull,hr]
    rfl

include hc in
theorem mix_moment (F : Finset Cell) (k : ℕ) :
    moment (neelMixture Φ p) F k = ∫ d, moment (Φ d) F k ∂(p : Measure Direction) :=
  mix_read hc p F _

theorem integral_deviation {D : Type} [MeasurableSpace D] {μ : Measure D}
    [IsProbabilityMeasure μ] {f g : D → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ d, (f d)^2 ≤ g d) : (∫ d, f d ∂μ)^2 ≤ ∫ d, g d ∂μ := by
  let c := ∫ d, f d ∂μ
  have hm : (fun d => (2*c) * f d - c^2) ≤ g := fun d => by nlinarith [h d,sq_nonneg (f d - c)]
  have ht := integral_mono ((hf.const_mul _).sub (integrable_const _)) hg hm
  simp only [Pi.sub_apply] at ht
  rw [integral_sub (hf.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at ht
  change c^2 ≤ _
  change 2*c*c - c^2 ≤ _ at ht
  linarith
end ZWindow
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

namespace ZWindow

/-- The staggered magnetization assigned by the sphere theorem to an extremal state. -/
def z (d : Direction) := R*d.val.2

theorem continuous_z : Continuous z := by unfold z; fun_prop

variable {Φ : Direction → State} {p : ProbabilityMeasure Direction} {ω : State}

/-- Equality of the total and between-component variances suffices. The estimate is
uniform in the window shape and does not require a quantitative clustering rate. -/
theorem mixture_bound (hc : Continuous Φ) (hl : ∀ d, Local (Φ d))
    (hz : ∀ d x, stagger x * ((corr (Φ d) x x).re - 1/2) = z d)
    (hω : neelMixture Φ p = ω) (F : Finset Cell) (hF : F.Nonempty) (k : ℕ) :
    (moment ω F k - ∫ d, z d ^ k ∂(p : Measure Direction))^2 ≤
    (k:ℝ)^2 * (moment ω F 2 - ∫ d, z d ^ 2 ∂(p : Measure Direction)) := by
  let μ : Measure Direction := p
  have hi (n) : Integrable (fun d => moment (Φ d) F n) μ :=
    ((continuous_moment F n).comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj (n : ℕ) : Integrable (fun d => z d ^ n) μ :=
    (continuous_z.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← hω,mix_moment hc,mix_moment hc,← integral_sub (hi k) (hj k),← integral_sub (hi 2) (hj 2),
    ← integral_const_mul]
  exact integral_deviation ((hi k).sub (hj k)) (((hi 2).sub (hj 2)).const_mul _)
    (fun d => deviation (hl d) F hF (hz d) k)

theorem mixture_tendsto (hc : Continuous Φ) (hl : ∀ d, Local (Φ d))
    (hz : ∀ d x, stagger x * ((corr (Φ d) x x).re - 1/2) = z d)
    (hω : neelMixture Φ p = ω) (ht : TI ω)
    (hs : bz ω = ∫ d, z d ^ 2 ∂(p : Measure Direction)) (k : ℕ) :
    Tendsto (fun n => moment ω (Square.square n) k) atTop (𝓝 (∫ d, z d ^ k ∂(p : Measure Direction))) := by
  have hu : Tendsto (fun n => (k:ℝ)^2 *
      (moment ω (Square.square n) 2 - ∫ d, z d ^ 2 ∂(p : Measure Direction))) atTop (𝓝 0) := by
    simp_rw [second ht.1,← hs]
    simpa using (((bz_limit ht).sub_const (bz ω)).const_mul ((k:ℝ)^2))
  have hs' := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => sq_nonneg _) (fun n => mixture_bound hc hl hz hω (Square.square n)
      (by rw [box_eq]; exact Fourier.box_nonempty _) k)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.dist_eq] using hs'.sqrt

theorem gauge_invariant (ω : State) (F : Finset Cell) (k : ℕ) :
    moment (gauge ω) F k = moment ω F k := by
  have he (σ : Config F) : Diag.prob (pull (inPatch F) (gauge ω)) σ =
      Diag.prob (pull (inPatch F) ω) σ := by
    rw [gauge,rotate_pull]
    have hp : wordPhase (ε ∘ inPatch F) (matrixWord σ σ) = 1 := by
      unfold matrixWord matrixList
      induction Finset.univ.toList (α := ↥F) with
      | nil => simp [wordPhase]
      | cons x xs ih =>
        simp only [List.flatMap_cons,wordPhase,List.map_append,List.prod_append] at ih ⊢
        rw [ih]
        cases σ x <;> simp [letter,ε_conj,ε_square]
    simp only [Diag.prob,Diag.entry,rotate,hp,one_mul]
  simp only [moment,read,Diag.mean,he]

end ZWindow
end Hubbard
