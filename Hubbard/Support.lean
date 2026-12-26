module

public import Hubbard.ClockWords
public import Hubbard.Exchange

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Support
open Exchange Record

variable (o : Ordering X)

def In (S : Finset X) (A : Operator X) : Prop :=
  ∀ (i j : X) (s t : Bool), i ∉ S → j ∉ S → Commute A (bilinear o i s j t)

variable {o} {S T : Finset X} {A B : Operator X}

theorem In.mono (h : In o S A) (hst : S ⊆ T) : In o T A :=
  fun i j s t hi hj => h i j s t (fun h => hi (hst h)) (fun h => hj (hst h))

theorem In.mul (ha : In o S A) (hb : In o S B) : In o S (A*B) :=
  fun i j s t hi hj => (ha i j s t hi hj).mul_left (hb i j s t hi hj)

theorem In.sub (ha : In o S A) (hb : In o S B) : In o S (A-B) :=
  fun i j s t hi hj => (ha i j s t hi hj).sub_left (hb i j s t hi hj)

theorem In.add (ha : In o S A) (hb : In o S B) : In o S (A+B) :=
  fun i j s t hi hj => (ha i j s t hi hj).add_left (hb i j s t hi hj)

theorem In.scale (ha : In o S A) (z : ℂ) : In o S (z • A) :=
  fun i j s t hi hj => (ha i j s t hi hj).smul_left z

theorem In.comm (ha : In o S A) (hb : In o S B) : In o S (bracket A B) :=
  (ha.mul hb).sub (hb.mul ha)

theorem identity (o : Ordering X) (S : Finset X) : In o S 1 :=
  fun _ _ _ _ _ _ => Commute.one_left _

variable (o)

theorem bil {i j : X} (hi : i ∈ S) (hj : j ∈ S) (s t : Bool) :
    In o S (bilinear o i s j t) := by
  intro k l a b hk hl
  have h : j ≠ k := by grind
  have g : i ≠ l := by grind
  apply sub_eq_zero.mp
  change bracket _ _ = _
  simp [bilinear,create,destroy,bracket_E_E,h,g]

theorem occ {i : X} (hi : i ∈ S) (s : Bool) : In o S (n o i s) := bil o hi hi _ _

theorem single_site {i : X} (hi : i ∈ S) (s : Bool) : In o S (single o i s) :=
  (occ o hi s).mul ((identity _ _).sub (occ o hi _))

def term (t u : ℝ) (i j : X) :=
  (t:ℂ) • Exchange.transfer o i j + ((u:ℂ)/4) • (single o i true + single o i false)

theorem term_sites {i j : X} (hi : i ∈ S) (hj : j ∈ S) (t u : ℝ) :
    In o S (term o t u i j) := by
  unfold term Exchange.transfer
  rw [Fintype.sum_bool]
  have hh (s : Bool) : In o S (link o i j s) := (bil o hi hj _ _).add (bil o hj hi _ _)
  exact ((hh _).add (hh _)).scale _ |>.add (((single_site o hi _).add (single_site o hi _)).scale _)

variable {o}

theorem In.far (ha : In o S A) {i j : X} (hi : i ∉ S) (hj : j ∉ S) (t u : ℝ) :
    bracket (term o t u i j) A = 0 := by
  have hl (s : Bool) : Commute A (link o i j s) :=
    (ha i j s s hi hj).add_right (ha j i s s hj hi)
  have hg (s : Bool) : Commute A (single o i s) :=
    (ha i i s s hi hi).mul_right
      ((Commute.one_right _).sub_right (ha i i (!s) (!s) hi hi))
  unfold term Exchange.transfer
  rw [Fintype.sum_bool]
  apply sub_eq_zero.mpr
  exact (((hl true).add_right (hl false)).smul_right (t:ℂ) |>.add_right
    (((hg true).add_right (hg false)).smul_right ((u:ℂ)/4))).symm

variable (o)

theorem single_bound (i : X) (s : Bool) : ‖single o i s‖ ≤ 2 := by
  have he (s : Bool) : ‖n o i s‖ ≤ 1 := Bound.bil o i s i s
  exact (Bound.mul (he _) (Bound.sub norm_one.le (he _))).trans_eq (by norm_num)

theorem term_bound (t u : ℝ) (i j : X) : ‖term o t u i j‖ ≤ 4*|t|+|u| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,show ‖(4:ℂ)‖ = (4:ℝ) by norm_num]
  exact (add_le_add (mul_le_mul_of_nonneg_left (transfer_norm o i j) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (Bound.add (single_bound o i true) (single_bound o i false))
      (by positivity))).trans_eq (by ring)

theorem diagonal_part (i : X) :
    single o i true + single o i false =
      n o i true + n o i false - (n o i true * n o i false + n o i true * n o i false) := by
  simp only [Record.single,Bool.not_true,Bool.not_false,mul_sub,mul_one,n_commute o i i false true]
  abel

theorem decompose (G : Lattice X) (t u e : ℝ) :
    -Current.shifted G o t u e =
      Exchange.sum G (term o t u) + ((e:ℂ) - (u:ℂ)/2*size X) • 1 := by
  simp only [Exchange.sum,term,diagonal_part,Finset.sum_add_distrib,← Finset.smul_sum]
  rw [show (∑ p : Edge X, Exchange.transfer o p.1 (tip G p)) = _ from sum_transfer o G]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Current.shifted,centered,H,doublons,N]
  module

variable {L : ℕ} (he : Even (L+3))

def touch (S : Finset (Site L)) : Finset (Bond L) :=
  Finset.univ.filter fun e => e.1 ∈ S ∨ tip (squareBox he) e ∈ S

theorem touch_le (S : Finset (Site L)) : (touch he S).card ≤ S.card * 4 := by
  have hh : touch he S ⊆ S.biUnion fan := by
    intro e h
    rcases (Finset.mem_filter.mp h).2 with h|h
    · exact Finset.mem_biUnion.mpr ⟨_,h,fan_start _⟩
    exact Finset.mem_biUnion.mpr ⟨_,h,fan_end he _⟩
  exact ((Finset.card_le_card hh).trans Finset.card_biUnion_le).trans
    ((Finset.sum_le_sum (fun x _ => fan_bound x)).trans_eq (by simp))

variable {o' : Ordering (Site L)} {S' : Finset (Site L)} {M : Operator (Site L)}

theorem nearby (h : In o' S' M) {e : Bond L} (hmem : e ∈ touch he S')
    (t u : ℝ) :
    ∃ S : Finset (Site L), S.card ≤ S'.card+1 ∧
      In o' S (bracket (term o' t u e.1 (tip (squareBox he) e)) M) := by
  rcases (Finset.mem_filter.mp hmem).2 with hi|hj
  · refine ⟨insert (tip (squareBox he) e) S',Finset.card_insert_le ..,
      (term_sites _ (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self ..) _ _).comm
        (h.mono (Finset.subset_insert ..))⟩
  exact ⟨insert e.1 S',Finset.card_insert_le ..,
    (term_sites _ (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) _ _).comm
      (h.mono (Finset.subset_insert ..))⟩

theorem restrict (h : In o' S' M) (t u e : ℝ) :
    bracket (-Current.shifted (squareBox he) o' t u e) M =
      ∑ p ∈ touch he S', bracket (term o' t u p.1 (tip (squareBox he) p)) M := by
  rw [decompose o',Current.left_add,Current.left_smul,
    show bracket 1 M = 0 by simp [bracket],smul_zero,add_zero,Exchange.sum,sum_bracket]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro p hp hq
  rw [touch,Finset.mem_filter] at hq
  exact h.far (fun hi => hq ⟨hp,Or.inl hi⟩) (fun hj => hq ⟨hp,Or.inr hj⟩) _ _

end Support
end Hubbard.Electron
