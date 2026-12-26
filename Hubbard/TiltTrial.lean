module

public import Hubbard.TiltedEstimate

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

def rootExp (s : Space X → ℝ) (r : Space X) := Real.exp (s r/2)

omit [Fintype X] in
@[fun_prop] theorem rootExp_cont (cs : Continuous s) : Continuous (rootExp s) :=
  (cs.div_const _).rexp

omit [Fintype X] in
theorem rootExp_sq (s : Space X → ℝ) (x : Space X) : rootExp s x ^ 2 = Real.exp (s x) := by
  rw [rootExp,Real.exp_half,Real.sq_sqrt (Real.exp_pos _).le]

def value (G : Lattice X) (o : Ordering X) (ψ : Ket X) (p : ProbabilityMeasure Axis)
    (s : Space X → ℝ) (A : Operator X) :=
  (∫ r, (ev (ray G o ψ (rootExp s) r) A).re ∂base X p) /
    Bias.moment (outcomes G o ψ p) s

def Penalizes (G : Lattice X) (o : Ordering X) (ψ : Ket X) (t u v : ℝ) (A : Operator X) : Prop :=
  ∀ φ : Ket X, mass φ = 1 → Half o φ →
    t^2/u * (v - (ev φ A).re) ≤ energy G o t u φ - energy G o t u ψ

theorem Penalizes.scale (h : Penalizes G o ψ t u v A) (hf : Half o φ) :
    t^2/u * (v*mass φ - (ev φ A).re) ≤ energy G o t u φ - energy G o t u ψ * mass φ := by
  by_cases h0 : φ = 0
  · subst φ; simp [mass_zero_wave,energy,ev]
  obtain ⟨z,hz⟩ := normalize_wave φ (mass_pos h0)
  have hp := mul_le_mul_of_nonneg_right (h _ hz (smul_eigen z hf)) (mass_nonneg φ)
  rw [mass_smul] at hz
  unfold energy at *
  simp only [ev_scale,Complex.smul_re,smul_eq_mul] at hp
  rw [mul_assoc _ (_-_) _,sub_mul,sub_mul,mul_right_comm (‖z‖^2) _ (mass φ),
    mul_right_comm (‖z‖^2) _ (mass φ),hz,one_mul,one_mul] at hp
  exact hp

variable {L : ℕ} {he : Even (L+3)} {ξ : Ket (Site L)}
    {S₀ : Finset (Site L)} {s₀ : Space (Site L) → ℝ}
local notation "Λ" => squareBox he
local notation "Ω" => spinOrder (Site L)

theorem rootExp_energy (hp : MeasurePreserving opposite (ref p) (ref p))
    (hu : 0 < u) (h : Ground Λ Ω t u ξ) (hs : Slope Λ S₀ s₀ b)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (cs : Continuous s₀) :
    (∫ r, drift Λ Ω ξ t u (energy Λ Ω t u ξ) (rootExp s₀) r ∂base (Site L) p) ≤
      t^2/u * (16384*b^2*S₀.card * Bias.moment (outcomes Λ Ω ξ p) s₀) := by
  let l : Empty → Space (Site L) → ℝ := Empty.elim
  have hc : Cost Λ (fun _ => ∅) (fun _ => 0) l 0 0 :=
    ⟨le_rfl,by simp,fun j => j.elim,fun _ _ _ _ _ j => j.elim⟩
  have hh := total_energy hp hu h hs hb hb' hc cs (fun j => j.elim)
  have eq : ∀ σ, rayWeight s₀ l σ = rootExp s₀ := by
    intro σ;funext x;simp [rayWeight,choiceWeight,Coin.root,rootExp]
  have ef : price S₀ b 0 0 (fun _ => ∅) (fun _ => 0) s₀ l =
      fun x => 16384*b^2*S₀.card*Real.exp (s₀ x) := by
    funext x;simp [price,fee]
  simp only [eq,ef,integral_const_mul,sum_const,card_univ] at hh
  rw [show Fintype.card (Config Empty) = 1 by simp [Config],one_smul] at hh
  exact hh

theorem Penalizes.bound {A : Operator (Site L)} (h : Penalizes Λ Ω ξ t u v A)
    (hp : Mixed.Uniform p) (hm : MeasurePreserving opposite (ref p) (ref p))
    (ht : 0 < t) (hu : 0 < u) (hg : Ground Λ Ω t u ξ)
    (hs : Slope Λ S₀ s₀ b) (hb : 0 ≤ b) (hb' : b ≤ 1) (cs : Continuous s₀) :
    v - value Λ Ω ξ p s₀ A ≤ 16384*b^2*S₀.card := by
  let := prob_outcomes Λ Ω ξ hp hg.1
  let ρ := ray Λ Ω ξ (rootExp s₀)
  have cr : Continuous ρ := ray_cont Λ Ω ξ (rootExp_cont cs)
  have ca : Continuous (fun r => (ev (ρ r) A).re) := Complex.continuous_re.comp ((continuous_ev A).comp cr)
  have cm : Continuous (fun r => mass (ρ r)) := continuous_mass.comp cr
  have hc : Continuous (fun r => t^2/u * (v * mass (ρ r) - (ev (ρ r) A).re)) :=
    continuous_const.mul ((continuous_const.mul cm).sub ca)
  have hl := integral_mono (μ:=base (Site L) p)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((drift_cont Λ Ω ξ t u (energy Λ Ω t u ξ) (rootExp_cont cs)).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (fun r => h.scale (ray_half Λ Ω ξ hg.2.1 (rootExp s₀) r))
  replace hl := hl.trans (rootExp_energy hm hu hg hs hb hb' cs)
  rw [integral_const_mul,integral_sub
    ((cm.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
    (ca.integrable_of_hasCompactSupport (.of_compactSpace _)),integral_const_mul] at hl
  have hh := le_of_mul_le_mul_left hl (by positivity : 0 < t^2/u)
  unfold ρ at hh
  rw [ray_integral Λ Ω ξ hm (rootExp_cont cs)] at hh
  simp only [rootExp_sq] at hh
  rw [value,sub_le_comm,le_div_iff₀ (Bias.positive _ cs),sub_mul]
  unfold Bias.moment
  unfold Bias.moment at hh
  linarith only [hh]

variable {Z : Finset X} {d : Space X → ℝ}

omit [Fintype X] in
theorem Slope.dist_pair (hs : Slope G S s b) (hb : 0 ≤ b) (hb' : 2*b ≤ 1)
    (hz : Z.card ≤ 2) (r : Space X) :
    (rootExp s r-rootExp s (freeze Z r))^2 ≤ 4*b^2*Real.exp (s r) := by
  have hh : |s r-s (freeze Z r)| ≤ 2*b := by
    refine (hs.sites.change Z r).trans ?_
    apply (sum_le_card_nsmul _ _ b fun i _ => by split <;> simp [hb]).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) hb
  exact (expWeight_dist (hh.trans hb')).trans (mul_le_mul_of_nonneg_right
    (by have h := pow_le_pow_left₀ (abs_nonneg _) hh 2; rw [sq_abs] at h; linarith) (Real.exp_pos _).le)

theorem Slope.cost_pair (hs : Slope G S s b) (hb : 0 < b) (hb' : 2*b ≤ 1)
    (cs : Continuous s) (hz : Z.card ≤ 2) (hc : 0 ≤ C)
    (μ : Measure (Space X)) [IsProbabilityMeasure μ] :
    squareCost μ C b (rootExp s) (fun x => rootExp s (freeze Z x)) ≤
      9*b*C*Bias.moment μ s := by
  have hd : Continuous (fun x => (rootExp s x-rootExp s (freeze Z x))^2) := by fun_prop
  have hi := integral_mono (hd.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((Bias.int_exp μ cs).const_mul (4*b^2)) (hs.dist_pair hb.le hb' hz)
  rw [integral_const_mul] at hi
  unfold squareCost
  simp only [rootExp_sq]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hi (by positivity :
    0 ≤ C * (b⁻¹+1))) _).trans ?_
  have h : 1 + 4*(1+b) ≤ 9 := by linarith
  have hx := mul_le_mul_of_nonneg_right h (show 0 ≤ b*C*Bias.moment μ s from
    mul_nonneg (mul_nonneg hb.le hc) (Bias.positive _ cs).le)
  unfold Bias.moment at hx ⊢
  convert hx using 1 <;> field_simp

def Represents (G : Lattice X) (o : Ordering X) (p : ProbabilityMeasure Axis)
    (d : Space X → ℝ) (A : Operator X) (w : ℝ) : Prop :=
  Continuous d ∧ ∀ {ψ : Ket X}, mass ψ = 1 → ∀ {s : Space X → ℝ} {S : Finset X} {b : ℝ},
    Slope G S s b → 0 < b → 2*b ≤ 1 → Continuous s →
      |(∫ r, d r ∂Bias.law (outcomes G o ψ p) s) - value G o ψ p s A| ≤ 18*b*w

theorem represents (hp : Mixed.Uniform p) (hm : MeasurePreserving opposite (ref p) (ref p))
    (hc : 0 ≤ C) (cd : Continuous d) (hd : ∀ r, |d r| ≤ C) (hz : Z.card ≤ 2)
    (hy : DependsOn d Z) (hA : quantize G o p (fun x => d x) = A) :
    Represents G o p d A C := by
  refine ⟨cd,?_⟩
  intro ψ hv s S b hs hb hb' cs
  let := prob_outcomes G o ψ hp hv
  have hh := (unfreeze G o ψ hp hv hm hb (rootExp_cont cs) cd hd hy).trans
    (mul_le_mul_of_nonneg_left (hs.cost_pair hb hb' cs hz hc _) (by norm_num))
  simp only [rootExp_sq,mul_comm (Real.exp _),meanTest,test,hA] at hh
  rw [Bias.expect _ cs d,value,← sub_div,abs_div,abs_of_pos (Bias.positive _ cs),
    div_le_iff₀ (Bias.positive _ cs)]
  exact hh.trans_eq (by ring)

end Readout
end Hubbard.Electron
