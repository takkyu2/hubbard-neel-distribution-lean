module

public import Hubbard.Attain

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
open Support Current

variable {G : Lattice X} {t u e τ v ε : ℝ} {D : ℕ} {Y : Finset X} {P : Operator X}

/-- A real skew insertion in the electron variables together with
a sign approximation in the reflected frame. -/
structure Accessible (G : Lattice X) (t u e τ : ℝ) (D : ℕ) (Y : Finset X)
    (P : Operator X) (v ε : ℝ) : Prop where
  support : In (spinOrder _) Y P
  skew : Pᴴ = -P
  test : Attain G t u e τ D Y (act (shiba G (spinOrder X))ᴴ P) v ε

namespace Accessible
theorem widen (h : Accessible G t u e τ D Y P v ε)
    {v' ε' : ℝ} (hv : v ≤ v') (he : ε ≤ ε') :
    Accessible G t u e τ D Y P v' ε' :=
  ⟨h.support,h.skew,h.test.weaken hv he⟩

theorem sum {Z : I → Operator X} {w δ : I → ℝ}
    (h : ∀ i, Accessible G t u e τ D Y (Z i) (w i) (δ i)) (a : I → ℝ) :
    Accessible G t u e τ D Y (∑ i, (a i:ℂ) • Z i)
      (∑ i, |a i| * w i) (∑ i, |a i| * δ i) := by
  refine ⟨?_,?_,?_⟩
  · intro x y s q hx hy
    exact Commute.sum_left _ _ _ fun i _ => ((h i).support x y s q hx hy).smul_left _
  · simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
      Complex.star_def,Complex.conj_ofReal,(fun i => (h i).skew),smul_neg,Finset.sum_neg_distrib]
  · simp only [act_sum,act_smul]
    exact Attain.mix (fun i => (h i).test) a

theorem neg (h : Accessible G t u e τ D Y P v ε) :
    Accessible G t u e τ D Y (-P) v ε := by
  simpa using sum (fun _ : Unit => h) (fun _ => -1)

theorem self {Z : I → Operator X} {T : I → Finset X}
    (h : ∀ i, Accessible G t u e τ D (T i) (Z i) v ε) :
    IsSelfAdjoint (Complex.I • ∑ i, Z i) := by
  change (Complex.I • ∑ i, Z i)ᴴ = _
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,(fun i => (h i).skew),
    Complex.star_def,Complex.conj_I,Finset.sum_neg_distrib,neg_smul,smul_neg,neg_neg]

end Accessible

structure Cell (t u τ h W η : ℝ) (D M b j : ℕ) : Prop where
  repulsive : 0 < u
  step : 0 ≤ τ
  cost : 0 ≤ W
  source : 0 ≤ h
  error : 0 ≤ η
  action : ((2*D+D:ℕ):ℝ)*|τ| * (8*(Support.rate t u*(M+1))) ≤ 1/2
  rare : toll M (h*W*b) ≤ 1
  extra : (M:ℝ)*slope j b (2*h*W) ≤ 1

variable {L M b j : ℕ} (he : Even (L+3)) {h : ℝ}
local notation "Λ" => squareBox he
local notation "ω" => spinOrder (Site L)
local notation "U" => shiba Λ ω

theorem accessible_order (par : Cell t u τ h v ε D M b j)
    (hg : (generator Λ t u e).PosSemidef)
    (T : I → Finset (Site L)) (Z : I → Operator (Site L))
    (hz : ∀ i, Accessible Λ t u e τ D (T i) (Z i) v ε)
    (hb : ∀ x, (labels T x).card ≤ b) (hm : ∀ i, (T i).card ≤ M) :
    h • (Complex.I • ∑ i, Z i) ≤
      baseCost (Fintype.card I) j M (2*h*v) (h*v*b) (h*ε) •
        (1 : Operator (Site L)) + ((2*D:ℕ)*τ) • shifted Λ ω t u e := by
  have hu := shiba_gate Λ ω
  have h0 := act_self (Accessible.self hz) Uᴴ
  rw [act_smul,act_sum] at h0
  have hp (i : I) : Support.In ω (T i) (act U (act Uᴴ (Z i))) := by
    rw [undo hu]
    exact (hz i).support
  choose F hf hw h1 using fun i => (hz i).test.test
  have hs (i : I) : ((2*D+D:ℕ):ℝ)*|τ| * (8*size_rate (T i) t u) ≤ 1/2 := by
    apply le_trans _ par.action
    unfold size_rate
    have hr := rate_nonneg t u
    gcongr
    exact hm i
  have ht := table_bound T par.repulsive.le par.step hg hp hf hs hw par.cost par.source
    par.error h1 hb hm par.rare par.extra
  have hh := main_order Λ t u e τ D rfl hg h0 ht
  have hi := act_order hh U
  simpa only [act_R,act_add,act_sum,act_smul,undo hu,hu.one,shift_ring] using hi

theorem form (par : Cell t u τ h v ε D M b j)
    {ψ : Ket (Site L)} (hg : Ground Λ ω t u ψ)
    (T : I → Finset (Site L)) (Z : I → Operator (Site L))
    (hz : ∀ i, Accessible Λ t u (energy Λ ω t u ψ) τ D (T i) (Z i) v ε)
    (hb : ∀ x, (labels T x).card ≤ b) (hm : ∀ i, (T i).card ≤ M)
    {φ : Ket (Site L)} (hf : Half ω φ) (hn : mass φ = 1) :
    h * |(ev φ (Complex.I • ∑ i, Z i)).re| ≤
      baseCost (Fintype.card I) j M (2*h*v) (h*v*b) (h*ε) +
        ((2*D:ℕ)*τ) * (energy Λ ω t u φ - energy Λ ω t u ψ) := by
  let E := energy Λ ω t u ψ
  have hp : (generator Λ t u E).PosSemidef := hg.legs_psd par.repulsive
  have h₀ := measured Λ ω t u E (accessible_order he par hp T Z hz hb hm) hf hn
  have h₁ := measured Λ ω t u E
    (accessible_order he par hp T (fun i => -Z i) (fun i => (hz i).neg) hb hm) hf hn
  have ev_neg (A : Operator (Site L)) : ev φ (-A) = -ev φ A := by
    simp only [ev,Matrix.neg_mulVec,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  rw [Finset.sum_neg_distrib,smul_neg,ev_neg,Complex.neg_re,mul_neg] at h₁
  conv_lhs => lhs; rw [← abs_of_nonneg par.source]
  rw [← abs_mul]
  exact abs_le.mpr ⟨neg_le.mp h₁,h₀⟩

end Cube
end Record
end Hubbard.Electron
