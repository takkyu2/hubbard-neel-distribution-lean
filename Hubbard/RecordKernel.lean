module

public import Hubbard.RecordFrame

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange
namespace IMS
variable {X : Type} [Fintype X] {G : Lattice X} {o : Ordering X}
    {i j k : X} {Y : Finset X} {A B : Operator X} {t u e : ℝ}
    {p q : Config X} {f g : Config X → ℝ} {ι : Type} [Fintype ι]

namespace Frame
variable (D : Frame o) (v : Ket X)

def element (A : Operator X) (p q : Config X) : ℝ := (ev v (D.P p * A * D.P q)).re

def amplitude (p : Config X) := ‖Bound.vector (D.P p *ᵥ v)‖

def portion (i : X) (p : Config X) := ‖Bound.vector (bad i *ᵥ (D.P p *ᵥ v))‖

theorem element_adj (h : Aᴴ = A) (p q : Config X) :
    D.element v A p q = D.element v A q p := by
  have hh := congrArg Complex.re (ev_adjoint v (D.P p * A * D.P q))
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,D.adj,D.adj,h,
    ← mul_assoc,Complex.conj_re] at hh
  exact hh.symm

theorem element_smul (t : ℝ) (A : Operator X) (p q : Config X) :
    D.element v ((t:ℂ) • A) p q = t*D.element v A p q := by
  rw [element,Matrix.mul_smul,Matrix.smul_mul,ev_smul,Complex.re_ofReal_mul];rfl

theorem form (A : Operator X) (f g : Config X → ℝ) :
    (ev v (D.diag f * A * D.diag g)).re = ∑ p, ∑ q, f p * g q * D.element v A p q := by
  rw [diag,Finset.sum_mul,Finset.sum_mul,ev_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [diag,Finset.mul_sum,ev_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,ev_smul,ev_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,element,mul_assoc (f p)]

theorem diag_one : D.diag (fun _ => 1) = 1 := by
  simp only [diag,Complex.ofReal_one,one_smul,D.total]

theorem diag_cost (A : Operator X) (f : Config X → ℝ) :
    (ev (D.wave v f) A).re = ∑ p, ∑ q, f p*f q*D.element v A p q := by
  rw [wave,ev_post,D.diag_adj,D.form]

theorem element_diag (hc : ∀ p, Commute (D.P p) A) (hp : p ≠ q) :
    D.element v A p q = 0 := by
  simp [element,(hc p).eq,mul_assoc,D.orth hp,ev]

theorem cost_diag (hc : ∀ p, Commute (D.P p) A) (f : Config X → ℝ) :
    (ev (D.wave v f) A).re = ∑ p, f p^2*D.element v A p p := by
  rw [D.diag_cost]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single p,pow_two]
  · exact fun q _ h => by rw [D.element_diag v hc (Ne.symm h),mul_zero]
  simp

theorem amplitude_sq (p : Config X) :
    D.amplitude v p ^ 2 = D.element v 1 p p := by
  rw [amplitude,Bound.vec_mass,mass_proj _ (D.adj p) (D.sq p),element,mul_one,D.sq]

theorem portion_sq (i : X) (p : Config X) :
    D.portion v i p ^ 2 = D.element v (bad i) p p := by
  rw [portion,Bound.vec_mass,mass_proj _ (bad_adj i) (bad_sq i),ev_post,D.adj];rfl

theorem mass_wave (f : Config X → ℝ) :
    mass (D.wave v f) = ∑ p, f p ^ 2 * D.amplitude v p ^ 2 := by
  simp only [D.amplitude_sq]
  simpa only [ev_one,Complex.ofReal_re] using
    D.cost_diag v (fun _ => Commute.one_right _) f

theorem bad_wave (f : Config X → ℝ) (i : X) :
    (ev (D.wave v f) (bad i)).re = ∑ p, f p ^ 2 * D.portion v i p ^ 2 := by
  simp only [D.portion_sq]
  exact D.cost_diag v (fun p => D.defects p i) f

theorem wave_one : D.wave v (fun _ => 1) = v := by rw [wave,diag_one,Matrix.one_mulVec]

theorem amplitude_sum : ∑ p, D.amplitude v p ^ 2 = mass v := by
  simpa only [wave_one,one_pow,one_mul] using (D.mass_wave v (fun _ => 1)).symm

theorem portion_sum (i : X) : ∑ p, D.portion v i p ^ 2 = (ev v (bad i)).re := by
  simpa only [wave_one,one_pow,one_mul] using (D.bad_wave v (fun _ => 1) i).symm

end Frame

end IMS
end Hubbard.Electron
