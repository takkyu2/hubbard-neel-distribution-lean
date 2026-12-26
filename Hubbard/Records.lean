module

public import Hubbard.Paths
public import Hubbard.ProductLimit
public import Hubbard.Center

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

open Fermion
variable (G : Lattice X) (t u e : ℝ)


/-- Two branches at a marked site. -/
def pin (i : X) (s : Bool) : Op X := if s then density i else 1 - density i

theorem pin_adj (i : X) (s : Bool) : (pin i s)ᴴ = pin i s := by
  cases s <;> simp [pin,density,E_adj]

def idle : Op X :=
  kinetic G t + ((u:ℂ) / 4 * size X - (e:ℂ) / 2) • 1

theorem idle_adj : (idle G t u e)ᴴ = idle G t u e := by
  simp only [idle,Matrix.conjTranspose_add,(kinetic_adj G t).eq,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,size,Complex.star_def,map_sub,map_mul,map_div₀,
    map_natCast,map_ofNat,Complex.conj_ofReal]

def generator : Operator X := legs G (spinOrder X) t u - (e:ℂ) • 1

theorem resolve (A : Op X) (i : X) :
    ∑ s : Bool, pin i s * A * pin i s =
      (A - (density i * A + A * density i)) + (density i * A * density i + density i * A * density i) := by
  rw [Fintype.sum_bool]
  simp only [pin,ite_true,Bool.false_eq_true,ite_false]
  noncomm_ring

theorem resolve_total (A : Op X) :
    ∑ p : X × Bool, pin p.1 p.2 * A * pin p.1 p.2 =
      size X • A - ((∑ i : X, density i) * A + A * ∑ i : X, density i) +
        ((∑ i : X, density i * A * density i) + ∑ i : X, density i * A * density i) := by
  simp only [Fintype.sum_prod_type,resolve,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,size,Nat.cast_smul_eq_nsmul,Finset.sum_mul,Finset.mul_sum]

theorem generator_apply (ψ : Ket X) :
    coeff (generator G t u e *ᵥ ψ) =
    idle G t u e * coeff ψ + coeff ψ * idle G t u e -
    ((u:ℂ)/2) • ∑ p : X × Bool, pin p.1 p.2 * coeff ψ * pin p.1 p.2 := by
  rw [generator,coeff_legs,resolve_total]
  simp only [Reflection.residual,oneLeg,idle,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one]
  module


abbrev Mark (X : Type) := Option (X × Bool)

def step (h : ℝ) : Mark X → Op X
  | none => 1 - (h:ℂ) • idle G t u e
  | some p => (Real.sqrt (h*u/2):ℂ) • pin p.1 p.2

def approx (h : ℝ) : Operator X :=
  1 + h • (-generator G t u e) + (h*h) • cp (idle G t u e)

theorem cp_scaled (A : Op X) (x : ℝ) (hx : 0 ≤ x) :
    cp ((Real.sqrt x:ℂ) • A) = (x:ℂ) • cp A := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  rw [cp_apply,Matrix.smul_mulVec,coeff_smul,cp_apply,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt hx]

theorem plain_step {h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) :
    plain (step G t u e h) = approx G t u e h := by
  rw [plain_eq,Fintype.sum_option]
  simp only [step,cp_scaled _ _ (by positivity : 0 ≤ h*u/2),← Finset.smul_sum]
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  simp only [approx,← Complex.coe_smul,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.neg_mulVec,Matrix.sum_mulVec,coeff_add,coeff_smul,coeff_sum,cp_apply,
    Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,idle_adj,pin_adj,Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,
    one_mul,mul_one,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hn (φ : Ket X) : coeff (-φ) = -coeff φ := rfl
  rw [hn,generator_apply]
  module


theorem approx_deriv (τ : ℝ) :
    HasDerivAt (fun h : ℝ => approx G t u e (τ*h)) (τ • (-generator G t u e)) 0 := by
  have hd := (hasDerivAt_id' (0:ℝ)).const_mul τ
  simpa [approx,Pi.add_def] using!
    (((hd.smul_const (-generator G t u e)).const_add 1).add
    ((hd.mul hd).smul_const (cp (idle G t u e))))

def law (τ : ℝ) (n : ℕ) :=
  history (step G t u e (τ*(n:ℝ)⁻¹)) n

theorem law_limit {τ : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ τ) :
    Tendsto (fun n => plain (law G t u e τ n)) atTop
      (𝓝 (Flow.U (-generator G t u e) τ)) := by
  have hh := ProductLimit.product (approx_deriv G t u e τ) (by simp [approx])
  exact hh.congr fun n => by rw [law,plain_history,plain_step G t u e hu (by positivity)]

theorem limit_phase {τ : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ τ)
    (hg : (generator G t u e).PosSemidef)
    (w : ∀ n, (Fin n → Mark X) → ℂ) (hw : ∀ n f, ‖w n f‖ ≤ 1) {P : Operator X}
    (hp : Tendsto (fun n => paths (law G t u e τ n) (w n)) atTop (𝓝 P)) :
    ‖P‖ ≤ 1 :=
  (le_of_tendsto_of_tendsto' hp.norm (law_limit G t u e hu ht).norm
    (fun n => phase_contraction _ (hw n))).trans (contraction_time hg ht)

theorem uniform_phase {τ : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ τ)
    (hg : (generator G t u e).PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w : (Fin n → Mark X) → ℂ, (∀ f, ‖w f‖ ≤ 1) →
      ‖paths (law G t u e τ n) w‖ < 1+ε := by
  have hh := (contraction_time hg ht).trans_lt (lt_add_of_pos_right _ hε)
  filter_upwards [(law_limit G t u e hu ht).norm.eventually (gt_mem_nhds hh)] with n hn w hw
  exact (phase_contraction _ hw).trans_lt hn

end Record
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

variable (G : Lattice X) (t u : ℝ)

/-- Spin-resolved single-occupancy projections before particle-hole conjugation. -/
def single (o : Ordering X) (i : X) (s : Bool) := n o i s * (1 - n o i (!s))

theorem cp_pin_up (i : X) : cp (pin i true) = n (spinOrder X) i true * n (spinOrder X) i false := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  rw [cp_apply,pin_adj,← Matrix.mulVec_mulVec,n,n,coeff_bilinear_up,coeff_bilinear_dn,
    E_transpose,mul_assoc]
  rfl

theorem cp_pin_down (i : X) :
    cp (pin i false) = (1 - n (spinOrder X) i false) * (1 - n (spinOrder X) i true) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  rw [cp_apply,pin_adj,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
    coeff_sub]
  simp only [n,coeff_bilinear_dn,E_transpose,Matrix.sub_mulVec,Matrix.one_mulVec,coeff_sub,
    coeff_bilinear_up,pin,Bool.false_eq_true,ite_false,density,mul_sub,sub_mul,one_mul,mul_one]

theorem pin_single (i : X) (s : Bool) :
    act (shiba G (spinOrder X)) (cp (pin i s)) = single (spinOrder X) i s := by
  cases s
  · rw [cp_pin_down,(shiba_gate ..).act_mul,act_sub,act_sub,(shiba_gate ..).one,
      shiba_n_dn,shiba_n_up,sub_sub_cancel]
    rfl
  rw [cp_pin_up,(shiba_gate ..).act_mul,shiba_n_up,shiba_n_dn]
  rfl

theorem sign_single (o : Ordering X) (i : X) :
    single o i true - single o i false = (2:ℂ) • sz o i := by
  simp only [single,Bool.not_true,Bool.not_false,sz,mul_sub,mul_one,
    n_commute o i i false true]
  module

theorem actual {ψ : Ket X} (h : Ground G (spinOrder X) t u ψ) (hu : 0 < u) {τ : ℝ}
    (ht : 0 ≤ τ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w : (Fin n → Mark X) → ℂ, (∀ f, ‖w f‖ ≤ 1) →
      ‖paths (law G t u (energy G (spinOrder X) t u ψ) τ n) w‖ < 1+ε :=
  uniform_phase G t u _ hu.le ht (h.legs_psd hu) hε

end Record
end Hubbard.Electron
