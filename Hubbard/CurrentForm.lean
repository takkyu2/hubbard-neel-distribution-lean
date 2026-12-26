module

public import Hubbard.SpinCurrent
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

namespace Cube
open Circuit Flip
variable {m : ℕ} {I : Type} [Fintype I]
open Current
variable (G : Lattice X) (o : Ordering X) (t u e : ℝ)

theorem order_eval {A B : Operator X} (h : A ≤ B) (v : Ket X) :
    (ev v A).re ≤ (ev v B).re := by
  have hp := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  have hx : 0 ≤ (ev v (B-A)).re := hp.re_dotProduct_nonneg _
  rwa [ev_sub,Complex.sub_re,sub_nonneg] at hx

theorem scale_eval (A : Operator X) (v : Ket X) (c : ℝ) :
    (ev v (c • A)).re = c * (ev v A).re := by
  rw [← Complex.coe_smul,ev_smul,Complex.re_ofReal_mul]

theorem gap {v : Ket X} (hv : Half o v) (hn : mass v = 1) :
    (ev v (shifted G o t u e)).re = energy G o t u v - e := by
  rw [Current.shifted,ev_sub,ev_smul,ev_one,hn,Complex.ofReal_one,mul_one,Complex.sub_re,
    Complex.ofReal_re,energy,ev,centered_half G t u hv]
  rfl

theorem measured {Z : Operator X} {w h δ : ℝ}
    (hZ : h • Z ≤ w • 1 + δ • shifted G o t u e)
    {v : Ket X} (hv : Half o v) (hn : mass v = 1) :
    h * (ev v Z).re ≤ w + δ * (energy G o t u v - e) := by
  have h1 := order_eval hZ v
  rwa [ev_add,Complex.add_re,scale_eval,scale_eval,scale_eval,ev_one,hn,
    Complex.ofReal_one,Complex.one_re,mul_one,gap G o t u e hv hn] at h1

variable {l n M b j : ℕ} {h τ A W r d : ℝ}
    {L : ℕ} (he : Even (L+3))

local notation "Λ" => squareBox he
local notation "ω" => spinOrder (Site L)

/-- A canonical electronic current bound. Arbitrary normalized comparison vectors
are allowed in the half-filled subspace, with no condition on spin or translation. -/
theorem current_inequality (ht : 0 < t)
    (par : Admissible (4*l+1) (2*l) n M b j t u h τ (A*(4/t)^(2*l)) W r d)
    {ψ : Ket (Site L)} (hg : Ground Λ ω t u ψ)
    (Y : I → Finset (Site L)) (x y : I → Site L) (a : I → ℝ)
    (ha : ∀ i, |a i| ≤ A)
    (hp : ∀ i, Current.Walk Λ (Y i) (x i) (y i) l)
    (hw : 2*A + expense (4*l+1) (2*l) n u τ (A*(4/t)^(2*l)) ≤ W)
    (hb : ∀ x, (labels Y x).card ≤ b) (hm : ∀ i, (Y i).card ≤ M)
    {v : Ket (Site L)} (hv : Half ω v) (hn : mass v = 1) :
    h * |(ev v (Complex.I • ∑ i, skew ω x y a i)).re| ≤
      baseCost (Fintype.card I) j M (2*h*W) (h*W*b)
        (h*precision (4*l+1) (2*l) n u τ (A*(4/t)^(2*l)) r d) +
          ((2*(4*l+1)*n:ℕ)*τ) * (energy Λ ω t u v - energy Λ ω t u ψ) := by
  let E := energy Λ ω t u ψ
  have hg' : (generator Λ t u E).PosSemidef := hg.legs_psd par.repulsive
  have hi := fun f hf => measured Λ ω t u E
    (current_order he t u E ht par hg' Y x y f hf hp hw hb hm) hv hn
  have hg₀ := hi a ha
  have hg₁ := hi (fun i => -a i) (fun i => by simpa only [abs_neg] using ha i)
  have hz : (∑ i, skew ω x y (fun i => -a i) i) = -(∑ i, skew ω x y a i) := by
    simp only [skew,Complex.ofReal_neg,neg_smul,Finset.sum_neg_distrib]
  have ev_neg (Z : Operator (Site L)) : ev v (-Z) = -ev v Z := by
    simp only [ev,Matrix.neg_mulVec,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  rw [hz,smul_neg,ev_neg,Complex.neg_re] at hg₁
  conv_lhs => lhs; rw [← abs_of_nonneg par.source]
  rw [← abs_mul]
  exact abs_le.mpr ⟨by rw [mul_neg] at hg₁; exact neg_le.mp hg₁,hg₀⟩

end Cube
end Record
end Hubbard.Electron
