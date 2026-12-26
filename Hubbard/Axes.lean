module

public import Hubbard.MatrixState
public import Hubbard.Euler
public import Mathlib.Analysis.Convex.Integral

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace

namespace Canonical
variable {o : Ordering X} {ρ Q B : Operator X} {v : Ket X}


variable {D : Operator X} {h a τ : ℝ}



theorem Bound.change (hb : Bound o Q D h a τ) {U : Operator X} (hu : IsGate U)
    (ht : Commute (N o true + N o false) U) (hd : Commute D U) :
    Bound o (act U Q) D h a τ := by
  intro v hv hn
  have hh : Half o (U *ᵥ v) := (Gate.eigen hu _ _ _).mpr (by rwa [hu.fixed ht])
  have hw := hb hh ((act_norm hu v).trans hn)
  rw [ev_post,ev_post,show Uᴴ * D * U = D from hu.fixed hd] at hw
  exact hw

def offset (G : Lattice X) (o : Ordering X) (t u e : ℝ) : Operator X :=
  H G o t u - (e:ℂ) • 1

variable (G : Lattice X) (o : Ordering X) (t u e : ℝ)

theorem rotate_total (θ ϕ : ℝ) :
    Commute (N o true + N o false) (rotateSpin o θ ϕ) := by
  have hs (s : Bool) := (N_comm o true s).add_left (N_comm o false s)
  have hm := (plus_total o).symm.sub_right (minus_total o).symm
  exact (((hm.smul_right (1/2:ℂ)).smul_right θ).exp_right).mul_right
    ((((hs true).sub_right (hs false)).smul_right (Complex.I/2)).smul_right ϕ).exp_right

theorem rotate_H (θ ϕ : ℝ) :
    Commute (H G o t u) (rotateSpin o θ ϕ) := by
  have hm := (plus_H G o t u).symm.sub_right (minus_H G o t u).symm
  have hs := (N_H G o true t u).symm.sub_right (N_H G o false t u).symm
  exact (((hm.smul_right (1/2:ℂ)).smul_right θ).exp_right).mul_right
    ((hs.smul_right (Complex.I/2)).smul_right ϕ).exp_right

theorem rotate_offset (θ ϕ : ℝ) :
    Commute (offset G o t u e) (rotateSpin o θ ϕ) :=
  (rotate_H G o t u θ ϕ).sub_left ((Commute.one_left _).smul_left _)

theorem offset_unit (hn : mass v = 1) :
    (ev v (offset G o t u e)).re = energy G o t u v - e := by
  rw [offset,ev_sub,ev_smul,ev_one,hn,Complex.ofReal_one,mul_one,Complex.sub_re,Complex.ofReal_re]
  rfl

theorem offset_trace (ρ : Operator X) :
    value ρ (offset G o t u e) = value ρ (H G o t u) - e * ρ.trace.re := by
  rw [value,offset,mul_sub,Matrix.mul_smul,mul_one,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,smul_eq_mul,Complex.re_ofReal_mul]
  rfl



open Record
variable {p α δ : ℝ}

/-- One common pair of Euler angles per superposition. The support labels and their
ordering may vary between different members. -/
def portfolio {L : ℕ} (he : Even (L+3)) (k l M b m : ℕ) (A x : ℝ) :
    Set (Operator (Site L)) :=
  {F | ∃ (I : Type) (_ : Fintype I) (Z : I → Finset (Site L)) (V : I → Operator (Site L))
         (θ ϕ : ℝ), Fintype.card I = m ∧
       (∀ i, Signal.Family (squareBox he) (Z i) k l (x^((-86:ℝ)/100)) (x^((109:ℝ)/100)) A (V i)) ∧
       (∀ v, (Cube.labels Z v).card ≤ b) ∧ (∀ i, (Z i).card ≤ M) ∧
       F = act (rotateSpin (spinOrder _) θ ϕ) (Complex.I • ∑ i, V i)}

theorem common_axis (k : ℕ) (hp : 2 ≤ p) (ha : α < 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {L l M b m : ℕ} {A t u h : ℝ} (he : Even (L+3)), 0 < u →
      Cube.Rates.Window l M b A (t/u) h x p α δ →
      ∀ {ψ : Ket (Site L)}, Ground (squareBox he) (spinOrder _) t u ψ →
      ∀ Q ∈ portfolio he k l M b m A x,
      Bound (spinOrder _) Q (offset (squareBox he) (spinOrder _) t u
        (energy (squareBox he) (spinOrder _) t u ψ)) h
        (m*h^2*Real.exp (71*δ*x)) (x^(-(1:ℝ)/3)/u) := by
  filter_upwards [Signal.Bounds.moderate k hp ha hd hd'] with x hw
  intro L l M b m A t u h he hu w ψ hg Q hQ
  obtain ⟨I,f,Z,V,θ,ϕ,rfl,hv,hp',hm,rfl⟩ := hQ
  refine Bound.change ?_ (rotateSpin_gate _ θ ϕ) (rotate_total _ θ ϕ) (rotate_offset ..)
  intro v hv' hn
  rw [offset_unit _ _ _ _ _ hn,div_mul_eq_mul_div]
  exact hw he hu w hg Z V hv hp' hm hv' hn


end Canonical
end Hubbard.Electron
