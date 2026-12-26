module

public import Hubbard.Euler
public import Hubbard.Weak

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion
variable {M : Type} [Fintype M]

def born (ψ : Wave M) (hn : mass ψ = 1) : Law (Config M) :=
  Law.ofWeights (fun σ => ‖ψ σ‖^2) (fun _ => sq_nonneg _) hn

def read (v : Config M → ℝ) : Op M := Matrix.diagonal fun σ => (v σ:ℂ)

theorem read_action (v : Config M → ℝ) (ψ : Wave M) (σ : Config M) :
    (read v *ᵥ ψ) σ = (v σ:ℂ) * ψ σ := Matrix.mulVec_diagonal _ _ _

theorem read_pow (v : Config M → ℝ) (k : ℕ) : read v ^ k = read (fun σ => v σ ^ k) := by
  simp only [read,Matrix.diagonal_pow,Complex.ofReal_pow]
  rfl

theorem read_ev (v : Config M → ℝ) (ψ : Wave M) (hn : mass ψ = 1) :
    ev ψ (read v) = ((born ψ hn).E v : ℂ) := by
  change ev ψ _ = ((∑ σ, ‖ψ σ‖^2 * v σ:ℝ):ℂ)
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [read_action,Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  ring

/-- Spectral measurement in an actual orthonormal eigenbasis. The unitary
sends the input vector to its amplitudes in that basis. -/
def Measured (ψ : Wave M) (A : Op M) (μ : ProbabilityMeasure ℝ) : Prop :=
  ∃ (U : Op M) (v : Config M → ℝ) (hn : mass (U *ᵥ ψ) = 1), IsGate U ∧
    A = act U (read v) ∧ μ = (born (U *ᵥ ψ) hn).measure v

variable {ψ : Wave M} {A : Op M} {μ ν : ProbabilityMeasure ℝ}

theorem Measured.integral (h : Measured ψ A μ) (k : ℕ) :
    (∫ t, t^k ∂(μ : Measure ℝ)) = (ev ψ (A^k)).re := by
  obtain ⟨U,v,hn,hU,rfl,rfl⟩ := h
  rw [Law.integral_measure,← Gate.mean hU,read_pow,read_ev _ _ hn,Complex.ofReal_re]

theorem Measured.push {U : Op M} (hU : IsGate U) (h : Measured (U *ᵥ ψ) A μ) :
    Measured ψ (act U A) μ := by
  obtain ⟨V,v,hn,hV,rfl,rfl⟩ := h
  refine ⟨V * U,v,by rwa [← Matrix.mulVec_mulVec],hV.mul hU,?_,?_⟩
  · simp only [act,Matrix.conjTranspose_mul,mul_assoc]
  simp only [Matrix.mulVec_mulVec]

theorem measured_read (ψ : Wave M) (hn : mass ψ = 1) (v : Config M → ℝ) :
    Measured ψ (read v) ((born ψ hn).measure v) := by
  refine ⟨1,v,by rwa [Matrix.one_mulVec],by simp [IsGate],by simp [act],?_⟩
  simp only [Matrix.one_mulVec]

end Hubbard.Electron

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion
variable {M : Type} [Fintype M]

open Polynomial

theorem interpolate (s : Finset ℝ) (f : ℝ → ℝ) :
    ∃ p : Polynomial ℝ, ∀ x ∈ s, p.eval x = f x := by
  let q (y : ℝ) := ∏ z ∈ s.erase y, (X - C z) * C (y-z)⁻¹
  refine ⟨∑ y ∈ s, C (f y) * q y,fun x hx => ?_⟩
  rw [eval_finsetSum,Finset.sum_eq_single_of_mem x hx]
  · rw [eval_mul,eval_C]
    suffices eval x (q x) = 1 by rw [this,mul_one]
    unfold q
    rw [eval_prod]
    apply Finset.prod_eq_one
    intro y hy
    simp only [eval_mul,eval_sub,eval_X,eval_C]
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm)
  intro y _ hy
  unfold q
  rw [eval_mul,eval_prod]
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hy,hx⟩) ?_)
  simp

theorem finite_unique {Ω Θ : Type} [Fintype Ω] [Fintype Θ]
    (ρ : Law Ω) (v : Ω → ℝ) (η : Law Θ) (w : Θ → ℝ)
    (h : ∀ k : ℕ, ρ.E (fun σ => v σ ^ k) = η.E (fun σ => w σ ^ k)) :
    ρ.measure v = η.measure w := by
  have hp (p : Polynomial ℝ) : ρ.E (fun σ => p.eval (v σ)) = η.E (fun σ => p.eval (w σ)) := by
    induction p using Polynomial.induction_on' with
    | add p q ih ik => simp only [eval_add,Law.add,ih,ik]
    | monomial k a => simp only [eval_monomial,Law.mul,h]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro B hB
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def,← measureReal_def,← integral_indicator_one hB,← integral_indicator_one hB]
  rw [Law.integral_measure,Law.integral_measure]
  obtain ⟨p,hh⟩ := interpolate (Finset.univ.image v ∪ Finset.univ.image w) (B.indicator 1)
  simpa only [fun i => hh (v i) (by simp),fun i => hh (w i) (by simp)] using hp p

variable {ψ φ : Wave M} {A B : Op M} {μ ν : ProbabilityMeasure ℝ}

theorem Measured.congr (h : Measured ψ A μ) (h' : Measured φ B ν)
    (he : ∀ k : ℕ, (ev ψ (A^k)).re = (ev φ (B^k)).re) : μ = ν := by
  have h0 (k : ℕ) := (h.integral k).trans ((he k).trans (h'.integral k).symm)
  obtain ⟨U,v,hn,_,_,rfl⟩ := h
  obtain ⟨V,w,hm,_,_,rfl⟩ := h'
  exact finite_unique _ _ _ _ (fun k => by simpa only [Law.integral_measure] using h0 k)

theorem Measured.unique (h : Measured ψ A μ) (h' : Measured ψ A ν) : μ = ν :=
  h.congr h' (fun _ => rfl)

theorem Measured.replace (h : Measured ψ A μ) {φ : Wave M} (hn : mass φ = 1)
    (he : ∀ k : ℕ, (ev ψ (A^k)).re = (ev φ (A^k)).re) : Measured φ A μ := by
  obtain ⟨U,v,_,hU,ha,_⟩ := show Measured ψ A μ from h
  have hh : Measured φ A ((born (U *ᵥ φ) ((act_norm hU φ).trans hn)).measure v) :=
    ⟨U,v,_,hU,ha,rfl⟩
  exact (h.congr hh he).symm ▸ hh

end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open MeasureTheory
variable (G : Lattice X) (o : Ordering X)

def zSite (σ : Config (Mode X)) (i : X) : ℝ :=
  ((if σ (i,true) then 1 else 0) - (if σ (i,false) then 1 else 0)) / 2

def zSign (σ : Config (Mode X)) (i : X) : ℝ := G.sign i * zSite σ i

omit [Fintype X] in
theorem zSite_bound (σ : Config (Mode X)) (i : X) : |zSite σ i| ≤ 1/2 := by
  unfold zSite
  split_ifs <;> norm_num

omit [Fintype X] in
theorem zSign_bound (σ : Config (Mode X)) (i : X) : |zSign G σ i| ≤ 1/2 := by
  have hs : |G.sign i| = 1 := by
    rcases mul_self_eq_one_iff.mp (G.unit i) with he|he <;> simp [he]
  rw [zSign,abs_mul,hs,one_mul]
  exact zSite_bound _ _

theorem sz_action (i : X) (ψ : Ket X) (σ : Config (Mode X)) :
    (sz o i *ᵥ ψ) σ = (zSite σ i:ℂ) * ψ σ := by
  simp only [sz,n_eq,Matrix.smul_mulVec,Matrix.sub_mulVec,Pi.smul_apply,Pi.sub_apply,
    number_action,smul_eq_mul,zSite]
  cases σ (i,true) <;> cases σ (i,false) <;> simp
  ring

theorem sz_read (i : X) : sz o i = read (fun σ => zSite σ i) := by
  apply Matrix.ext_iff_mulVec.mpr
  exact fun ψ => funext fun σ => (sz_action o i ψ σ).trans (read_action (fun τ => zSite τ i) ψ σ).symm

variable [Nonempty X]

def zValue (σ : Config (Mode X)) : ℝ := Window.avg (zSign G σ)

theorem zValue_bound (σ : Config (Mode X)) : |zValue G σ| ≤ 1/2 :=
  (Law.uniform X).abs_bound (zSign_bound G σ)

theorem Mz_read : Mz G o = read (zValue G) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  simp only [Mz,staggered,average,Matrix.smul_mulVec,Matrix.sum_mulVec,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,sz_action,read_action,zValue,Window.avg_eq,zSign,div_eq_inv_mul,size,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,
    ← mul_assoc,← Finset.sum_mul]

def zDistribution (ψ : Ket X) (hn : mass ψ = 1) : ProbabilityMeasure ℝ :=
  (born ψ hn).measure (zValue G)

theorem zmoment (ψ : Ket X) (hn : mass ψ = 1) (k : ℕ) :
    moment ψ (Mz G o) k = Window.whole (born ψ hn) (zSign G) k := by
  rw [moment,Mz_read,read_pow,read_ev _ _ hn,Complex.ofReal_re]
  rfl

theorem measured_z (ψ : Ket X) (hn : mass ψ = 1) :
    Measured ψ (Mz G o) (zDistribution G ψ hn) := by
  rw [Mz_read]
  exact measured_read _ _ _

end Hubbard.Electron

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion
variable {M : Type} [Fintype M]

variable {ψ : Wave M} {A U : Op M} {μ : ProbabilityMeasure ℝ}

theorem Measured.pull (hU : IsGate U) (h : Measured ψ (act U A) μ) :
    Measured (U *ᵥ ψ) A μ := by
  have he : Uᴴ *ᵥ U *ᵥ ψ = ψ := Gate.cancel hU ψ
  have ha : act Uᴴ (act U A) = A := by
    simp only [act,Matrix.conjTranspose_conjTranspose,← mul_assoc,hU.rev,one_mul]
    rw [mul_assoc,hU.rev,mul_one]
  rw [← ha]
  exact Measured.push hU.adj (by rwa [he])

theorem read_scale (r : ℝ) (v : Config M → ℝ) :
    (r:ℂ) • read v = read (fun σ => r * v σ) := by
  ext i j : 1
  by_cases he : i = j <;> simp [read,he]

end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open MeasureTheory

variable [Nonempty X] {ψ : Ket X} {o : Ordering X}

theorem Singlet.measuredAlong (h : Singlet o ψ) (hn : mass ψ = 1)
    (G : Lattice X) {a : ℝ × ℝ × ℝ} (ha : Direction a) :
    Measured ψ (along G o a) (zDistribution G ψ hn) := by
  obtain ⟨U,hU,hψ,hA⟩ := ha.gate o
  rw [← hA G]
  exact Measured.push hU (by rw [hψ ψ h]; exact measured_z G o ψ hn)

theorem Singlet.q_bound (h : Singlet o ψ) (hn : mass ψ = 1) (G : Lattice X) :
    Electron.q G o ψ ∈ Set.Icc (0:ℝ) (3/4) := by
  rw [h.q]
  change 3 * moment ψ (Mz G o) 2 ∈ _
  rw [zmoment G o ψ hn,Set.mem_Icc]
  let ρ := born ψ hn
  have hh : (0:ℝ) ≤ ρ.E (fun σ => zValue G σ ^ 2) := by
    rw [← ρ.const 0]; exact ρ.mon fun σ => sq_nonneg _
  have hi : ρ.E (fun σ => zValue G σ ^ 2) ≤ 1/4 := by
    rw [← ρ.const (1/4)]
    exact ρ.mon fun σ => by
      change zValue G σ ^ 2 ≤ (1:ℝ)/4
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (zValue_bound G σ) 2).trans (by norm_num)
  change 0 ≤ 3 * ρ.E (fun σ => zValue G σ ^ 2) ∧ 3 * ρ.E (fun σ => zValue G σ ^ 2) ≤ 3/4
  constructor <;> linarith

namespace Square
variable {L : ℕ} {he : Even (L+3)} {v w : Ket (Site L)} {t u : ℝ}

theorem measured (h : GS he t u v) (ht : 0 < t) (hu : 0 < u)
    {a : ℝ × ℝ × ℝ} (ha : Direction a) :
    Measured v (along (squareBox he) (spinOrder _) a) (zDistribution (squareBox he) v h.1) :=
  (singlet h ht hu).measuredAlong h.1 _ ha

theorem measured_shiba (h : GS he t u v) (h' : GS he t (-u) w) (ht : 0 < t) (hu : 0 < u)
    {A : Operator (Site L)} {μ : ProbabilityMeasure ℝ}
    (hm : Measured v (act (shiba (squareBox he) (spinOrder _)) A) μ) : Measured w A μ := by
  have hg := shiba_gate (squareBox he) (spinOrder (Site L))
  apply (Measured.pull hg hm).replace h'.1
  intro k
  rw [transfer h h' ht hu,ev_post]
  rfl

theorem measured_pseudo (h : GS he t u v) (h' : GS he t (-u) w) (ht : 0 < t) (hu : 0 < u)
    {a : ℝ × ℝ × ℝ} (ha : Direction a) :
    Measured w (pseudoAlong (squareBox he) (spinOrder _) a) (zDistribution (squareBox he) v h.1) := by
  apply measured_shiba h h' ht hu
  rw [shiba_along]
  exact measured h ht hu ha

theorem measured_charge (h : GS he t u v) (h' : GS he t (-u) w) (ht : 0 < t) (hu : 0 < u) :
    Measured w (charge (squareBox he) (spinOrder _))
      ((born v h.1).measure (fun σ => 2 * zValue (squareBox he) σ)) := by
  apply measured_shiba h h' ht hu
  rw [shiba_charge,Mz_read,← Complex.ofReal_ofNat (n := 2),read_scale]
  exact measured_read _ _ _

end Square
end Hubbard.Electron
