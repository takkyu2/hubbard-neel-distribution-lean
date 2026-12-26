module

public import Hubbard.PlotSizes

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R P E U V : Finset X} {f g a b w : X → ℝ}
  {A B C M δ ε : ℝ} {τ : X → X} {locked : Prop}
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal
variable {n L l j k d : ℕ} {z o : Site L} {s t : Signal.Index} {W : Finset (Site L)}
open Weave
variable {p : Plane} {r r' : Space (Site L)} {i : Site L}
variable {c σ : ℝ} {m N : ℕ} {R P E : Finset (Site L)} {α : Probe W n l}
  {x : ℝ} {he : Even (L+3)} {F : W → Space (Site L) → ℝ}
open Fermion
variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Finset (Site L)}
    {Z : ι → Finset (Site L)} {D : ι → κ → Finset (Site L)} {π : Config κ}
open Cascade
variable {G : ∀ i, Probe (Q i) n l} {J : ι → Finset κ} {price : κ → ℝ}
  {score : κ → Space (Site L) → ℝ} {F : Label Q → Space (Site L) → ℝ}
  {P E : ι → Finset (Site L)}
variable {μ : Measure (Space (Site L))} {T : Finset κ} {w : κ → ℝ} {d k : ℝ}
  {P E : Space (Site L) → ι → Finset (Site L)}
variable {S : Finset (Site L)} {B₀ : ℕ}
open Real
variable {ν : Measure (Space (Site L))} [IsProbabilityMeasure ν]

def tally (Z : ι → Finset (Site L)) : ℝ := ∑ i, ((Z i).card:ℝ)

def common (Z : ι → Finset (Site L)) (P : Space (Site L) → ι → Finset (Site L))
    (r : Space (Site L)) := tally (fun i => Z i ∩ P r i)

def borders (G : ∀ i, Probe (Q i) n l) (Z : ι → Finset (Site L)) (i : ι) :=
  wall (Q i) (Z i) (shift (G i).offset)

def base (G : ∀ i, Probe (Q i) n l) (Z : ι → Finset (Site L)) (C : ℝ) :=
  2/(l:ℝ)*(tally (fun i => Q i \ Z i)*C) + tally (borders G Z)*C +
    tally Z * exp (-(n:ℝ)^102)

theorem rest_form (G : ∀ i, Probe (Q i) n l) (Z : ι → Finset (Site L)) (C : ℝ)
    (P E : Space (Site L) → ι → Finset (Site L)) (r : Space (Site L)) :
    rest G Z C P E r = base G Z C +
      (common Q P r * (2/(l:ℝ)*(C+major n)) + common (borders G Z) P r * major n +
        common Z E r * (3*major n)) := by
  simp only [rest,residual,cost,base,common,borders,tally,mul_add,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem rest_expect (G : ∀ i, Probe (Q i) n l) (C : ℝ)
    (h₁ : Integrable (common Q P) ν)
    (h₂ : Integrable (common (borders G Z) P) ν) (h₃ : Integrable (common Z E) ν) :
    Integrable (rest G Z C P E) ν ∧
    (∫ r, rest G Z C P E r ∂ν) = base G Z C +
      ((∫ r, common Q P r ∂ν) * (2/(l:ℝ)*(C+major n)) +
       (∫ r, common (borders G Z) P r ∂ν) * major n +
       (∫ r, common Z E r ∂ν) * (3*major n)) := by
  have hi := h₁.mul_const (2/(l:ℝ)*(C+major n))
  have hj := h₂.mul_const (major n)
  have hk := h₃.mul_const (3*major n)
  rw [show rest G Z C P E = _ from funext (rest_form G Z C P E)]
  refine ⟨(integrable_const _).add ((hi.add hj).add hk),?_⟩
  have h₂' := hi.add hj
  have h₃' := h₂'.add hk
  simp only [Pi.add_def] at h₂' h₃'
  simp only
  rw [integral_add (integrable_const _) h₃',integral_add h₂' hk,integral_add hi hj,
    integral_mul_const,integral_mul_const,integral_mul_const]
  simp

def Rare (μ : Measure (Space (Site L))) (x k bound : ℝ) (Z : ι → Finset (Site L))
    (P : Space (Site L) → ι → Finset (Site L)) :=
  ∀ ν : Measure (Space (Site L)), IsProbabilityMeasure ν → Bias.Dominated μ ν (tiltCap x k) →
    Integrable (common Z P) ν ∧ (∫ r, common Z P r ∂ν) ≤ bound

theorem rest_small {u v y B F : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hl : x ≤ 2*y) (hy : 0 < y) (hc : C ≤ M) (hm : 0 < M)
    (h₀ : B ≤ x*d/8) (h₁ : 0 ≤ u) (h₂ : u ≤ x^2*d/(128*M))
    (h₃ : v ≤ x*d/(128*M)) (h₄ : F ≤ x*d/(128*M)) :
    B + (u*(2/y*(C+M)) + v*M + F*(3*M)) ≤ x*d/4 := by
  have h := mul_le_mul_of_nonneg_left (add_le_add hc (le_refl M)) (by positivity : 0 ≤ 2/y)
  have hh := mul_le_mul_of_nonneg_left h h₁
  have hu : u*(2/y*(M+M)) ≤ x*d/16 := by
    rw [show u*(2/y*(M+M)) = (4*u*M)/y by ring,div_le_iff₀ hy]
    rw [le_div_iff₀ (by positivity)] at h₂
    linarith only [h₂,mul_le_mul_of_nonneg_right hl (mul_nonneg hx hd)]
  rw [le_div_iff₀ (by positivity)] at h₃ h₄
  linarith only [hh,hu,h₀,h₃,h₄,mul_nonneg hx hd]

theorem remains_of_rare (h : Levels n c C) (hn : Large n) (hd : 0 ≤ d)
    (hl : exp x ≤ 2*(l:ℝ)) (hb : base G Z C ≤ exp x*d/8)
    (h₁ : Rare μ x k ((exp x)^2*d/(128*major n)) Q P)
    (h₂ : Rare μ x k (exp x*d/(128*major n)) (borders G Z) P)
    (h₃ : Rare μ x k (exp x*d/(128*major n)) Z E) :
    Remains μ x k d (rest G Z C P E) := by
  intro ν hv hu
  obtain ⟨hi,hi'⟩ := h₁ ν hv hu
  obtain ⟨hj,hj'⟩ := h₂ ν hv hu
  obtain ⟨hk,hk'⟩ := h₃ ν hv hu
  obtain ⟨he,ht⟩ := rest_expect G C hi hj hk
  have hc : C ≤ major n := h.upper.trans
    (exp_le_exp.mpr (pow_le_pow_right₀ hn.real_one (by norm_num)))
  have h₀ : 0 < (l:ℝ) := by linarith [exp_pos x]
  have hx : 0 ≤ ∫ r, common Q P r ∂ν := integral_nonneg fun r =>
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  exact ⟨he,ht.le.trans (rest_small (exp_pos x).le hd hl h₀ hc (exp_pos _)
    hb hx hi' hj' hk')⟩

end Hubbard.Flux
