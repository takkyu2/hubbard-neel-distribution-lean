module

public import Hubbard.SymbolSlope
public import Hubbard.SeparatingFields
public import Hubbard.CrossRead

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Readout Electron.Exchange Record Rotations LocalTurn
namespace Signal
variable {L : ℕ} {he : Even (L+3)} {p : ProbabilityMeasure Axis}
    {a : Mixed.V3} {g : Site L → ℝ} {S : Finset (Site L)}
    {m d b t u c : ℝ} {φ ψ : Ket (Site L)}
local notation "Y" => Site L
local notation "ω" => spinOrder (Site L)

def component (a : Mixed.V3) (r : Axis) :=
  a.1*mx r + a.2.1*my r + a.2.2*mz r

@[fun_prop] theorem component_cont (a : Mixed.V3) : Continuous (component a) := by
  unfold component;fun_prop

theorem component_bound (ha : Direction a) (r : Axis) : |component a r| ≤ 3/2 := by
  unfold Direction at ha
  unfold component
  rw [abs_le]
  constructor
  · linarith only [ha,m_norm r,sq_nonneg (3*a.1 + 2*mx r),sq_nonneg (3*a.2.1 + 2*my r),
      sq_nonneg (3*a.2.2 + 2*mz r)]
  linarith only [ha,m_norm r,sq_nonneg (3*a.1 - 2*mx r),sq_nonneg (3*a.2.1 - 2*my r),
    sq_nonneg (3*a.2.2 - 2*mz r)]

def operator (i : Y) (a : Mixed.V3) := (Torus.sign i:ℂ) • Mixed.localSpin ω i a

theorem quant_component (he : Even (L+3)) (hp : Mixed.Uniform p) (i : Y) (a : Mixed.V3) :
    quantize (squareBox he) ω p (fun r => (component a (r i):ℂ)) = operator i a := by
  have h (m : Axis → ℝ) (cm : Continuous m) (c : ℝ) :
      quantize (squareBox he) ω p (fun r => (c:ℂ) * m (r i)) =
        (c:ℂ) • Readout.read (squareBox he) ω p i (fun x => (m x:ℂ)) := by
    rw [quant_scale _ _ _ (fun r => (m (r i):ℂ)),Readout.one _ _ hp (fun x => (m x:ℂ))
      (by fun_prop)]
  simp only [component,Complex.ofReal_add,Complex.ofReal_mul]
  rw [quant_add _ _ _ (by fun_prop) (by fun_prop),quant_add _ _ _ (by fun_prop) (by fun_prop),
    h mx cont_mx,h my cont_my,h mz cont_mz,xspin _ _ hp,yspin _ _ hp,orient_z _ _ hp]
  change _ = (↑((squareBox he).sign i):ℂ) • Mixed.localSpin ω i a
  simp only [Mixed.localSpin,smul_add,smul_smul,mul_comm (↑((squareBox he).sign i):ℂ)]

def sample (g : Y → ℝ) (a : Mixed.V3) := projection g (component a)

def fieldOp (g : Y → ℝ) (a : Mixed.V3) := observable g (fun i => operator i a)

theorem replicate (he : Even (L+3)) (hp : Mixed.Uniform p)
    (hm : MeasurePreserving opposite (ref p) (ref p)) (ha : Direction a) (g : Y → ℝ) :
    Represents (squareBox he) ω p (sample g a) (fieldOp g a) ((∑ i, |g i|)*(3/2)) := by
  have hi (i : Y) : Represents (squareBox he) ω p (fun r => component a (r i))
      (operator i a) (3/2) := by
    refine represents hp hm (by norm_num) (by fun_prop) (fun _ => component_bound ha _)
      (Z:={i}) (by simp) ?_ (quant_component he hp i a)
    intro r r' h
    exact congrArg _ (h i (by simp))
  rw [sum_mul]
  exact Represents.sum hp (I:=univ)
    (D:=fun i r => g i * component a (r i)) (fun i _ => (hi i).smul (g i))

theorem fieldOp_ev (g : Y → ℝ) (a : Mixed.V3) (ψ : Ket Y) :
    (ev ψ (fieldOp g a)).re = Patch.momentField ψ a g := by
  simp only [fieldOp,observable,operator,ev_sum,ev_smul,Complex.re_ofReal_mul,
    Complex.re_sum,Patch.momentField,mul_assoc]

@[fun_prop] theorem sample_cont (g : Y → ℝ) (a : Mixed.V3) :
    Continuous (sample g a) := projection_cont _ (component_cont _) _

theorem sample_site (ha : Direction a) (hg : ∀ i, |g i| ≤ m) :
    SiteBound (sample g a) (fun _ => 3*m) := by
  intro i r r' hr
  simp only [sample,projection,← sum_sub_distrib]
  rw [sum_eq_single i]
  · rw [← mul_sub,abs_mul,mul_comm (3:ℝ)]
    apply mul_le_mul (hg i) _ (abs_nonneg _) ((abs_nonneg _).trans (hg i))
    exact (abs_sub _ _).trans ((add_le_add (component_bound ha _) (component_bound ha _)).trans_eq
      (by norm_num))
  · intro j _ hj
    rw [hr j hj,sub_self]
  simp

theorem sample_dep (ho : ∀ i ∉ S, g i = 0) (a : Mixed.V3) :
    DependsOn (sample g a) S := by
  intro r r' h
  unfold sample projection
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [h i hi]
  simp only [ho i hi,zero_mul]

theorem sample_slope (he : Even (L+3)) (ha : Direction a)
    (hg : ∀ i, |g i| ≤ m) (ho : ∀ i ∉ S, g i = 0) :
    Slope (squareBox he) (Halo.grow S 1) (sample g a) (6*m) := by
  rw [show 6*m = 2*(3*m) by ring]
  exact (sample_site ha hg).slope he (sample_dep ho a)

theorem source_estimate (he : Even (L+3)) (hp : Mixed.Uniform p)
    (hm : MeasurePreserving opposite (ref p) (ref p)) (ha : Direction a)
    (ht : 0 < t) (hu : 0 < u) (hg : Ground (squareBox he) ω t u ψ)
    {s : Space Y → ℝ} (cs : Continuous s) (hs : Slope (squareBox he) S s b)
    (hb : 0 < b) (hb' : 2*b ≤ 1) (hc : 0 ≤ c)
    (hw : ∀ φ : Ket Y, mass φ = 1 → Half ω φ →
      t^2/u * (c * Patch.momentField φ a g - d) ≤
        energy (squareBox he) ω t u φ - energy (squareBox he) ω t u ψ) :
    c * (∫ r, sample g a r ∂Bias.law (outcomes (squareBox he) ω ψ p) s) ≤
      d + 16384*b^2*S.card + 18*b*(c*((∑ i, |g i|)*(3/2))) := by
  have hv : Penalizes (squareBox he) ω ψ t u (-d) ((↑(-c):ℂ) • fieldOp g a) := by
    intro φ hn hf
    rw [ev_smul,Complex.re_ofReal_mul,fieldOp_ev,neg_mul,sub_neg_eq_add,neg_add_eq_sub]
    exact hw φ hn hf
  have hh := ((replicate he hp hm ha g).smul (-c)).penalty hv hp hm ht hu hg hs hb hb' cs
  rw [integral_const_mul,abs_neg,abs_of_nonneg hc] at hh
  linarith only [hh]

end Signal
end Hubbard
