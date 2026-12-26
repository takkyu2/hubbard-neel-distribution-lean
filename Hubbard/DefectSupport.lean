module

public import Hubbard.DefectParity
public import Hubbard.OnsiteTurn

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


open Support
variable {i : X} {S : Finset X}


variable {o}

theorem local_adj (h : In o S A) : In o S Aᴴ := by
  intro i j s t hi hj
  have hh := congrArg Matrix.conjTranspose (h j i t s hj hi).eq
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,bilinear_adj] at hh
  exact hh.symm

theorem local_scale (h : In o S A) (z : ℝ) : In o S (z • A) :=
  fun _ _ _ _ hi hj => (h _ _ _ _ hi hj).smul_left z

theorem away_local (h : In o S A) (hi : i ∉ S) : Commute (bad i) A := by
  have hg (s : Bool) : Commute A (Record.single o i s) :=
    (h i i s s hi hi).mul_right
      ((Commute.one_right _).sub_right (h i i (!s) (!s) hi hi))
  have hc : Commute A (good i) := (split_good o i).symm ▸ (hg true).add_right (hg false)
  have he := (Commute.one_right _).sub_right hc
  rw [good,sub_sub_cancel] at he
  exact he.symm

variable (o)

theorem local_lower (hi : i ∈ S) : In o S (lower o i) := by
  intro j k s t hj hk
  have g : i ≠ j := by grind
  have f : i ≠ k := by grind
  have ht (b : Bool) : Commute (bilinear o j s k t) (c o (i,true) b) := by
    apply sub_eq_zero.mp
    change bracket _ _ = _
    simp [bilinear,create,destroy,bracket_E_c,g.symm,f.symm]
  exact (((ht true).add_right (ht false)).mul_right (bad_bil_away o g f s t).symm).symm

theorem local_transfer (hi : i ∈ S) (hj : j ∈ S) :
    In o S (Exchange.transfer o i j) := by
  unfold Exchange.transfer
  rw [Fintype.sum_bool]
  have h (s : Bool) : In o S (link o i j s) := (bil o hi hj _ _).add (bil o hj hi _ _)
  exact (h _).add (h _)

theorem local_edge (hi : i ∈ S) (hj : j ∈ S) (e : Piece) :
    In o S (edge o i j e) := by
  intro k l s t hk hl
  exact (edge_built o i j e _
    (bad_bil_away o (by grind) (by grind) s t).symm
    (bad_bil_away o (by grind) (by grind) s t).symm
    (local_transfer o hi hj k l s t hk hl).symm).symm



theorem grow (G : Lattice X) (hi : i ∈ S) (w : List (Letter X)) :
    ∃ T : Finset X, S ⊆ T ∧ T.card ≤ S.card + 2*w.length ∧ In o T (nested o G i w) := by
  induction w with
  | nil => exact ⟨S,Finset.Subset.refl _,by simp,local_lower o hi⟩
  | cons a w ih =>
    obtain ⟨T,hT,hc,ht⟩ := ih
    let i₀ := a.1.1
    let j₀ := tip G a.1
    let U := insert i₀ (insert j₀ T)
    have h : T ⊆ U := Finset.Subset.trans (Finset.subset_insert ..) (Finset.subset_insert ..)
    refine ⟨U,hT.trans h,?_,(local_edge o (i:=i₀) (j:=j₀)
      (by simp [U]) (by simp [U]) a.2).comm (ht.mono h)⟩
    have h₁ := Finset.card_insert_le i₀ (insert j₀ T)
    have h₂ := Finset.card_insert_le j₀ T
    rw [List.length_cons]
    dsimp [U]
    omega


end Charge
end Hubbard.Electron
