module

public import Hubbard.TiltTrial

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations IMS IMS.Frame
variable {X : Type} [Fintype X] {G : Lattice X} {o : Ordering X}
    {i j k : X} {p : ProbabilityMeasure Axis} {A : Operator X}
    {s : Space X → ℝ} {b C w t u v : ℝ} {S : Finset X}
    {ψ φ : Ket X}
variable {d : Space X → ℝ} {ι : Type} {I : Finset ι}
  {D : ι → Space X → ℝ} {T : ι → Operator X} {W : ι → ℝ}

theorem value_sum (I : Finset ι) (T : ι → Operator X) (cs : Continuous s) :
    value G o ψ p s (∑ i ∈ I, T i) = ∑ i ∈ I, value G o ψ p s (T i) := by
  have hc (i : ι) : Continuous (fun r => (ev (ray G o ψ (rootExp s) r) (T i)).re) :=
    Complex.continuous_re.comp ((continuous_ev _).comp (ray_cont _ _ _ (rootExp_cont cs)))
  simp only [value,ev_sum,Complex.re_sum,integral_finsetSum _
    (fun i _ => (hc i).integrable_of_hasCompactSupport (.of_compactSpace _)),sum_div]

theorem value_scale (c : ℝ) :
    value G o ψ p s ((c:ℂ) • A) = c * value G o ψ p s A := by
  simp only [value,ev_smul,Complex.re_ofReal_mul,integral_const_mul,mul_div_assoc]

theorem Represents.sum (hp : Mixed.Uniform p) (h : ∀ i ∈ I, Represents G o p (D i) (T i) (W i)) :
    Represents G o p (fun r => ∑ i ∈ I, D i r) (∑ i ∈ I, T i) (∑ i ∈ I, W i) := by
  refine ⟨continuous_finsetSum _ fun i hi => (h i hi).1,?_⟩
  intro ψ hv s S b hs hb hb' cs
  let := prob_outcomes G o ψ hp hv
  let := Bias.prob (outcomes G o ψ p) cs
  rw [integral_finsetSum _ (fun i hi => (h i hi).1.integrable_of_hasCompactSupport
    (.of_compactSpace _)),value_sum I T cs,← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ I).trans (sum_le_sum fun i hi => (h i hi).2 hv hs hb hb' cs)

theorem Represents.uniform (hp : Mixed.Uniform p) (h : ∀ i ∈ I, Represents G o p (D i) (T i) w) :
    Represents G o p (fun r => ∑ i ∈ I, D i r) (∑ i ∈ I, T i) (I.card * w) := by
  simpa only [sum_const,nsmul_eq_mul] using Represents.sum hp (W:=fun _ => w) h

theorem Represents.smul (h : Represents G o p d A w) (c : ℝ) :
    Represents G o p (fun r => c * d r) ((c:ℂ) • A) (|c| * w) := by
  refine ⟨continuous_const.mul h.1,?_⟩
  intro ψ hv s S b hs hb hb' cs
  rw [integral_const_mul,value_scale,← mul_sub,abs_mul,mul_left_comm (18*b) |c|]
  exact mul_le_mul_of_nonneg_left (h.2 hv hs hb hb' cs) (abs_nonneg _)

theorem Represents.congr {d' : Space X → ℝ} {A' : Operator X} {w' : ℝ}
    (h : Represents G o p d A w) (hd : ∀ r, d r = d' r) (ha : A = A') (hw : w = w') :
    Represents G o p d' A' w' :=
  funext hd ▸ ha ▸ hw ▸ h

variable {L : ℕ} {he : Even (L+3)} {ξ : Ket (Site L)}
    {S₀ : Finset (Site L)} {s₀ : Space (Site L) → ℝ}
local notation "Λ" => squareBox he
local notation "Ω" => spinOrder (Site L)

theorem Represents.penalty {A : Operator (Site L)} {d : Space (Site L) → ℝ}
    (h : Represents Λ Ω p d A w) (hf : Penalizes Λ Ω ξ t u v A)
    (hp : Mixed.Uniform p) (hm : MeasurePreserving opposite (ref p) (ref p))
    (ht : 0 < t) (hu : 0 < u) (hg : Ground Λ Ω t u ξ)
    (hs : Slope Λ S₀ s₀ b) (hb : 0 < b) (hb' : 2*b ≤ 1) (cs : Continuous s₀) :
    v - (∫ r, d r ∂Bias.law (outcomes Λ Ω ξ p) s₀) ≤
      16384*b^2*S₀.card + 18*b*w := by
  have hh := hf.bound hp hm ht hu hg hs hb.le (by linarith) cs
  linarith only [hh,(abs_le.mp (h.2 hg.1 hs hb hb' cs)).1]

theorem Represents.tilt {A : Operator (Site L)} {d : Space (Site L) → ℝ} {c : ℝ}
    (h : Represents Λ Ω p d A w)
    (hf : ∀ φ : Ket (Site L), mass φ = 1 → Half Ω φ →
      t^2/u * c * (v - (ev φ A).re) ≤ energy Λ Ω t u φ - energy Λ Ω t u ξ)
    (hp : Mixed.Uniform p) (hm : MeasurePreserving opposite (ref p) (ref p))
    (ht : 0 < t) (hu : 0 < u) (hg : Ground Λ Ω t u ξ)
    (hs : Slope Λ S₀ s₀ b) (hb : 0 < b) (hb' : 2*b ≤ 1) (cs : Continuous s₀) :
    c * (v - ∫ r, d r ∂Bias.law (outcomes Λ Ω ξ p) s₀) ≤
      16384*b^2*S₀.card + 18*b*(|c| * w) := by
  have h₀ : Penalizes Λ Ω ξ t u (c*v) ((c:ℂ) • A) := by
    intro φ hn hh
    rw [ev_smul,Complex.re_ofReal_mul,← mul_sub,← mul_assoc]
    exact hf φ hn hh
  simpa only [integral_const_mul,← mul_sub] using
    (h.smul c).penalty h₀ hp hm ht hu hg hs hb hb' cs

end Readout
end Hubbard.Electron
