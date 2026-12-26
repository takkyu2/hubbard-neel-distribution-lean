module

public import Hubbard.WordBound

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
open Current Support

theorem undo {U : Operator X} (h : IsGate U) (A : Operator X) : act U (act Uᴴ A) = A := by
  simpa only [Matrix.conjTranspose_conjTranspose] using move_back h.adj A

theorem act_R (U A : Operator X) (c : ℝ) : act U (c • A) = c • act U A := by
  simpa only [Complex.coe_smul] using act_smul U A (c:ℂ)

theorem act_bound {U : Operator X} (hu : IsGate U) (A : Operator X) :
    ‖act U A‖ ≤ ‖A‖ := by
  have h := Bound.mul (Bound.mul (Bound.gate hu.adj).le (le_refl ‖A‖)) (Bound.gate hu).le
  simpa only [one_mul,mul_one,act] using h

theorem act_order {A B : Operator X} (h : A ≤ B) (U : Operator X) :
    act U A ≤ act U B := star_left_conjugate_le_conjugate h U

theorem act_self {A : Operator X} (h : IsSelfAdjoint A) (U : Operator X) :
    IsSelfAdjoint (act U A) := by
  change (act U A)ᴴ = _
  rw [← act_adj,show Aᴴ = A from h]

variable {N k n M b j : ℕ} {h τ c W r d : ℝ}
    {L : ℕ} (he : Even (L+3)) (t u e : ℝ)
local notation "G" => squareBox he
local notation "o" => spinOrder (Site L)
local notation "U" => shiba G o

theorem physical
    (par : Admissible N k n M b j t u h τ c W r d)
    (hg : (generator G t u e).PosSemidef)
    (Y : I → Finset (Site L)) (Z : I → Operator (Site L))
    (hz : IsSelfAdjoint (Complex.I • ∑ i, Z i))
    (hP : ∀ i, Support.In o (Y i) (Z i))
    (hc : ∀ i, Cost (alphabet G o t u e) (Y i) (Z i) N k c)
    (hw : ∀ i, ‖Z i‖ + expense N k n u τ c ≤ W)
    (hb : ∀ x, (labels Y x).card ≤ b) (hm : ∀ i, (Y i).card ≤ M) :
    h • (Complex.I • ∑ i, Z i) ≤
      baseCost (Fintype.card I) j M (2*h*W) (h*W*b) (h*precision N k n u τ c r d) •
        (1 : Operator (Site L)) + ((2*N*n:ℕ)*τ) • shifted G o t u e := by
  have hu := shiba_gate G o
  have hs := act_self hz Uᴴ
  rw [act_smul,act_sum] at hs
  have hp (i : I) : Support.In o (Y i) (act U (act Uᴴ (Z i))) := by rw [undo hu]; exact hP i
  have hh (i : I) : Cost (generators G t u e) (Y i) (act Uᴴ (Z i)) N k c := by
    have ha := (hc i).gate hu.adj
    simp only [← gen_eq,move_back hu] at ha
    exact ha
  have hx := words_order he t u e par hg Y (fun i => act Uᴴ (Z i)) hs hp hh
    (fun i => (add_le_add (act_bound hu.adj _) le_rfl).trans (hw i)) hb hm
  have hi := act_order hx U
  simpa only [act_R,act_add,act_sum,act_smul,undo hu,hu.one,shift_ring] using hi

end Cube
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

namespace Cube
open Circuit Flip
variable {m : ℕ} {I : Type} [Fintype I]
open Current Support

theorem twist_bound (o : Ordering X) (i j : X) : ‖Current.twist o i j‖ ≤ 2 := by
  exact (Bound.sub (Bound.mul (Bound.bil o i true i false) (Bound.bil o j false j true))
    (Bound.mul (Bound.bil o j true j false) (Bound.bil o i false i true))).trans_eq (by norm_num)

theorem twist_in (o : Ordering X) {Y : Finset X} {i j : X} (hi : i ∈ Y) (hj : j ∈ Y) :
    In o Y (Current.twist o i j) :=
  ((bil o hi hi true false).mul (bil o hj hj false true)).sub
    ((bil o hj hj true false).mul (bil o hi hi false true))

def skew (o : Ordering X) (x y : I → X) (a : I → ℝ) (i : I) :=
  ((a i):ℂ) • Current.twist o (x i) (y i)

theorem skew_self (o : Ordering X) (x y : I → X) (a : I → ℝ) :
    IsSelfAdjoint (Complex.I • ∑ i, skew o x y a i) := by
  change (Complex.I • ∑ i, skew o x y a i)ᴴ = _
  simp only [skew,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,twist_adj,
    Complex.star_def,Complex.conj_ofReal,Complex.conj_I,smul_neg,Finset.sum_neg_distrib,
    neg_smul,neg_neg]

variable {l n M b j : ℕ} {h τ A W r d : ℝ}
    {L : ℕ} (he : Even (L+3)) (t u e : ℝ)
local notation "G" => squareBox he
local notation "o" => spinOrder (Site L)

theorem current_order (ht : 0 < t)
    (par : Admissible (4*l+1) (2*l) n M b j t u h τ (A*(4/t)^(2*l)) W r d)
    (hg : (generator G t u e).PosSemidef)
    (Y : I → Finset (Site L)) (x y : I → Site L) (a : I → ℝ)
    (ha : ∀ i, |a i| ≤ A)
    (hp : ∀ i, Current.Walk G (Y i) (x i) (y i) l)
    (hw : 2*A + expense (4*l+1) (2*l) n u τ (A*(4/t)^(2*l)) ≤ W)
    (hb : ∀ x, (labels Y x).card ≤ b) (hm : ∀ i, (Y i).card ≤ M) :
    h • (Complex.I • ∑ i, skew o x y a i) ≤
      baseCost (Fintype.card I) j M (2*h*W) (h*W*b)
        (h*precision (4*l+1) (2*l) n u τ (A*(4/t)^(2*l)) r d) •
        (1 : Operator (Site L)) + ((2*(4*l+1)*n:ℕ)*τ) • shifted G o t u e := by
  refine physical he t u e par hg Y _ (skew_self ..) ?_ ?_ ?_ hb hm
  · intro i
    obtain ⟨hx,hy,_⟩ := ends G (hp i)
    exact (twist_in o (Y:=Y i) hx hy).scale _
  · intro i
    exact ((generate G o t u e ht (hp i)).scale (a i)).bound
      (mul_le_mul_of_nonneg_right (ha i) (by positivity))
  · intro i
    apply le_trans _ hw
    apply add_le_add _ le_rfl
    rw [skew,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_comm 2]
    exact mul_le_mul (ha i) (twist_bound ..) (norm_nonneg _) ((abs_nonneg _).trans (ha i))

end Cube
end Record
end Hubbard.Electron
