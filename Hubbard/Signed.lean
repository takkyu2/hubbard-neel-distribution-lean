module

public import Hubbard.LocalGrowth
public import Hubbard.Dilation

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

namespace Signed
open Exchange Support

variable (o : Ordering X) (t u e : ℝ) (b : Mask X)

def onsite (i : X) :=
  ∑ a : Bool, (b (i,a):ℂ) • single o i a

def bond (i j : X) := (t:ℂ) • Exchange.transfer o i j + ((u:ℂ)/4) • onsite o b i

theorem bond_eq (i j : X) :
    bond o t u b i j = Support.term o t u i j +
      ((u:ℂ)/4) • ∑ a : Bool, ((b (i,a):ℂ)-1) • single o i a := by
  simp only [bond,Support.term,onsite,Fintype.sum_bool]
  module

theorem bond_le (h : ∀ p, |b p| = 1) (i j : X) : ‖bond o t u b i j‖ ≤ 4*|t|+|u| := by
  have hs (s : Bool) : ‖(b (i,s):ℂ) • single o i s‖ ≤ 2 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,h,one_mul]
    exact single_bound ..
  unfold bond onsite
  rw [Fintype.sum_bool]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,show ‖(4:ℂ)‖ = (4:ℝ) by norm_num]
  exact (add_le_add (mul_le_mul_of_nonneg_left (transfer_norm o i j) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (Bound.add (hs true) (hs false))
      (by positivity))).trans_eq (by ring)

theorem bond_in {S : Finset X} {i j : X} (hi : i ∈ S) (hj : j ∈ S) :
    In o S (bond o t u b i j) := by
  rw [bond_eq,Fintype.sum_bool]
  exact (term_sites o hi hj t u).add
    ((((single_site o hi _).scale _).add ((single_site o hi _).scale _)).scale _)

theorem bond_out {S : Finset X} {i j : X} {A : Operator X}
    (h : In o S A) (hi : i ∉ S) (hj : j ∉ S) : Commute A (bond o t u b i j) := by
  have hl (s : Bool) : Commute A (link o i j s) :=
    (h i j s s hi hj).add_right (h j i s s hj hi)
  have hg (s : Bool) : Commute A (single o i s) :=
    (h i i s s hi hi).mul_right
      ((Commute.one_right _).sub_right (h i i (!s) (!s) hi hi))
  simp only [bond,onsite,Exchange.transfer,Fintype.sum_bool]
  exact (((hl true).add_right (hl false)).smul_right _).add_right
    ((((hg true).smul_right _).add_right ((hg false).smul_right _)).smul_right _)

theorem bond_congr (i j : X) {c : Mask X} (h : ∀ a, b (i,a) = c (i,a)) :
    bond o t u b i j = bond o t u c i j := by
  simp only [bond,onsite,h]

variable (G : Lattice X)
local notation "U" => shiba G (spinOrder X)

theorem drive_sum :
    act U (drive G t u e b) = Exchange.sum G (bond (spinOrder X) t u b)
      + ((e:ℂ) - (u:ℂ)/2*size X) • 1 := by
  have hn (A : Operator X) : act U (-A) = -act U A := by simp only [act,mul_neg,neg_mul]
  simp only [drive,act_add,hn,Current.shift_ring,Support.decompose,act_smul,
    potential,act_sum,pin_single,Exchange.sum,bond_eq,Finset.sum_add_distrib,← Finset.smul_sum]
  have hh (F : X → Operator X) : (∑ p : Exchange.Edge X, F p.1) = (∑ i, F i) + ∑ i, F i := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib]
  rw [hh (fun i => ∑ a : Bool, ((b (i,a):ℂ)-1) • single (spinOrder X) i a),
    Fintype.sum_prod_type (f:=fun p : X × Bool =>
    ((b p:ℂ)-1) • single (spinOrder X) p.1 p.2)]
  module

theorem undo (A : Operator X) : act U (act Uᴴ A) = A := by
  simpa using Current.move_back (shiba_gate G (spinOrder X)).adj A

theorem unwrap (A : Operator X) : act Uᴴ (act U A) = A :=
  Current.move_back (shiba_gate ..) _

def block (b c : Mask X) (i j : X) (A : Operator X) :=
  act Uᴴ (bond (spinOrder X) t u b i j * act U A -
    act U A * bond (spinOrder X) t u c i j)

theorem block_le {b c : Mask X} (hb : ∀ p, |b p| = 1) (hc : ∀ p, |c p| = 1)
    (i j : X) (A : Operator X) :
    ‖block t u G b c i j A‖ ≤ 2*(4*|t|+|u|)*‖A‖ := by
  have hU := shiba_gate G (spinOrder X)
  rw [block,gate_eq hU.adj]
  refine (Bound.sub (Bound.mul (bond_le _ _ _ b hb _ _) (gate_eq hU A).le)
    (Bound.mul (gate_eq hU A).le (bond_le _ _ _ c hc _ _))).trans_eq (by ring)

theorem block_in (b c : Mask X) {S : Finset X} {i j : X} (hi : i ∈ S) (hj : j ∈ S)
    {A : Operator X} (h : In (spinOrder X) S (act U A)) :
    In (spinOrder X) S (act U (block t u G b c i j A)) := by
  rw [block,undo]
  exact ((bond_in _ _ _ b hi hj).mul h).sub (h.mul (bond_in _ _ _ c hi hj))

theorem full_sum (b c : Mask X) (A : Operator X) :
    drive G t u e b * A - A * drive G t u e c =
    ∑ p : Edge X, block t u G b c p.1 (tip G p) A := by
  have hU := shiba_gate G (spinOrder X)
  apply Function.LeftInverse.injective (f:=act U) (g:=act Uᴴ) (unwrap G)
  simp only [act_sub,hU.act_mul,drive_sum,act_sum,block,undo,Exchange.sum,
    add_mul,mul_add,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,Finset.sum_sub_distrib]
  abel

variable {L : ℕ} (he : Even (L+3))

theorem restrict_sum {b c : Mask (Site L)} {T : Finset (Site L)}
    (hbc : ∀ i ∉ T, ∀ a, b (i,a) = c (i,a))
    {A : Operator (Site L)}
    (h : In (spinOrder (Site L)) T (act (shiba (squareBox he) (spinOrder _)) A)) :
    drive (squareBox he) t u e b * A - A * drive (squareBox he) t u e c =
      ∑ p ∈ touch he T, block t u (squareBox he) b c p.1 (tip (squareBox he) p) A := by
  rw [full_sum]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro p hp hnp
  have hi : p.1 ∉ T := fun h => hnp (Finset.mem_filter.mpr ⟨hp,Or.inl h⟩)
  have hj : tip (squareBox he) p ∉ T := fun h => hnp (Finset.mem_filter.mpr ⟨hp,Or.inr h⟩)
  rw [block,bond_congr _ _ _ b _ _ (hbc _ hi),(bond_out _ t u c h hi hj).eq,
    sub_self]
  simp [act]

end Signed
end Record
end Hubbard.Electron
