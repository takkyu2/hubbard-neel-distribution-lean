module

public import Hubbard.NestedCharge

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)





theorem lower_far {i j k : X} (h : k ≠ i) (h' : k ≠ j) (e : Piece) :
    Commute (lower o k) (edge o i j e) := by
  have hg (x : X) (hx : x ≠ k) : Commute (bad x) (lower o k) :=
    ((bad_away o hx true true).add_right (bad_away o hx true false)).mul_right (bad_comm x k)
  refine edge_built o i j e _ (hg _ h.symm).symm (hg _ h'.symm).symm ?_
  have ht (l m : X) (hl : k ≠ l) (hm : k ≠ m) (s b : Bool) :
      Commute (bilinear o l s m s) (c o (k,true) b) := by
    apply sub_eq_zero.mp
    change bracket _ _ = _
    simp [bilinear,create,destroy,bracket_E_c,hl.symm,hm.symm]
  have hz (b : Bool) : Commute (Exchange.transfer o i j) (c o (k,true) b) :=
    Commute.sum_left _ _ _ (fun s _ => (ht i j h h' s b).add_left (ht j i h' h s b))
  exact ((hz true).add_right (hz false) |>.mul_right (away o h h').symm).symm

variable {L : ℕ} (he : Even (L+3))
local notation "Λ" => squareBox he

def links (i : Site L) : List (Letter (Site L)) → Finset (Bond L)
  | [] => fan i
  | a::w => near he a.1 ∪ links i w

theorem links_card (i : Site L) (w : List (Letter (Site L))) :
    (links he i w).card ≤ 4 + 8*w.length := by
  induction w with
  | nil => simpa [links] using fan_bound i
  | cons a w ih =>
    rw [links,List.length_cons]
    exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add (near_bound he _) ih).trans_eq (by omega))

def choices (i : Site L) (w : List (Letter (Site L))) : Finset (Letter (Site L)) :=
  links he i w ×ˢ Finset.univ

theorem choices_bound (i : Site L) (w : List (Letter (Site L))) :
    (choices he i w).card ≤ 12 + 24*w.length := by
  have h : Fintype.card Piece = 3 := by decide
  rw [choices,Finset.card_product,Finset.card_univ,h]
  have := links_card he i w
  omega

variable (ω : Ordering (Site L))

theorem commutes {i : Site L} {w : List (Letter (Site L))}
    {a : Letter (Site L)} (h : a.1 ∉ links he i w) :
    Commute (nested ω Λ i w) (move ω Λ a) := by
  induction w with
  | nil =>
    apply lower_far
    · rintro rfl
      exact h (fan_start _)
    · rintro rfl
      exact h (fan_end he _)
  | cons z w ih =>
    have hz : a.1 ∉ near he z.1 := fun hz => h (Finset.mem_union_left _ hz)
    have ha : Commute (move ω Λ z) (move ω Λ a) :=
      far he hz (edge_built ω _ _ _) (edge_built ω _ _ _)
    have hw := ih (fun hw => h (Finset.mem_union_right _ hw))
    exact (ha.mul_left hw).sub_left (hw.mul_left ha)

theorem restricted (i : Site L) (w : List (Letter (Site L))) :
    ∑ a, nested ω Λ i (a::w) = ∑ a ∈ choices he i w, nested ω Λ i (a::w) := by
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro a _ ha
  have h : a.1 ∉ links he i w :=
    fun h => ha (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩)
  exact sub_eq_zero.mpr (commutes he ω h).symm

theorem local_generator (r E : ℝ) (i : Site L) (w : List (Letter (Site L))) :
    bracket (centered Λ ω r 1 - (E:ℂ) • 1) (nested ω Λ i w) =
    ((depth w : ℂ)/2) • nested ω Λ i w -
      (r:ℂ) • ∑ a ∈ choices he i w, nested ω Λ i (a::w) := by
  rw [Current.left_sub,ad_centered,restricted he,Current.left_smul]
  simp [bracket]

end Charge
end Hubbard.Electron
