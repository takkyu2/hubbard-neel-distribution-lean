module

public import Hubbard.PairCreation

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

variable {i j k l : X}

def Built (i j : X) (A : Operator X) : Prop :=
  ∀ T : Operator X, Commute T (bad i) → Commute T (bad j) → Commute T (transfer o i j) →
    Commute T A

theorem transfer_built (i j : X) : Built o i j (transfer o i j) := fun _ _ _ h => h

theorem make_built (i j : X) : Built o i j (make o i j) := fun _ hi hj h =>
  h.mul_right (((Commute.one_right _).sub_right hi).mul_right ((Commute.one_right _).sub_right hj))

theorem adj_built (i j : X) : Built o i j (make o i j)ᴴ := by
  rw [make_adj]
  exact fun _ hi hj h =>
    (((Commute.one_right _).sub_right hi).mul_right ((Commute.one_right _).sub_right hj)).mul_right h

theorem excite_built (i j : X) : Built o i j (excite o i j) :=
  fun T a b c => (make_built o i j T a b c).add_right (adj_built o i j T a b c)

theorem gen_built (i j : X) : Built o i j (gen o i j) :=
  fun T a b c => (make_built o i j T a b c).sub_right (adj_built o i j T a b c)

theorem disjoint_transfer (a : i ≠ k) (b : i ≠ l) (c : j ≠ k) (d : j ≠ l) :
    Commute (transfer o i j) (transfer o k l) := by
  apply sub_eq_zero.mp
  change bracket _ _ = _
  simp only [transfer,link,bilinear,create,destroy,sum_bracket,bracket_sum,bracket_add]
  have addb (x y z : Operator X) : bracket (x+y) z = bracket x z + bracket y z := by
    unfold bracket
    noncomm_ring
  simp [addb,bracket_E_E,a,b,c,d]

variable {o}

theorem Built.comm {A B : Operator X} (ha : Built o i j A) (hb : Built o k l B)
    (a : i ≠ k) (b : i ≠ l) (c : j ≠ k) (d : j ≠ l) : Commute A B := by
  apply hb
  · exact (ha _ (bad_comm ..) (bad_comm ..) (away o a.symm c.symm)).symm
  · exact (ha _ (bad_comm ..) (bad_comm ..) (away o b.symm d.symm)).symm
  exact (ha _ (away o a b).symm (away o c d).symm (disjoint_transfer o a b c d).symm).symm

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

theorem active_norm (i j : X) : ‖active i j‖ ≤ 1 := Bound.proj (active_adj i j) (active_sq i j)
theorem transfer_norm (i j : X) : ‖transfer o i j‖ ≤ 4 := Bound.both o i j
theorem make_norm (i j : X) : ‖make o i j‖ ≤ 4 :=
  (Bound.mul (transfer_norm o i j) (active_norm i j)).trans_eq (mul_one _)

theorem adj_norm (i j : X) : ‖(make o i j)ᴴ‖ ≤ 4 :=
  (Matrix.l2_opNorm_conjTranspose _).trans_le (make_norm o i j)

theorem excite_norm (i j : X) : ‖excite o i j‖ ≤ 8 :=
  (Bound.add (make_norm o i j) (adj_norm o i j)).trans_eq (by norm_num)

theorem gen_norm (i j : X) : ‖gen o i j‖ ≤ 8 :=
  (Bound.sub (make_norm o i j) (adj_norm o i j)).trans_eq (by norm_num)

variable (G : Lattice X)

abbrev Edge (X : Type) := X × Bool

def tip (e : Edge X) := G.next e.1 e.2

def sum (A : X → X → Operator X) : Operator X := ∑ e : Edge X, A e.1 (tip G e)

theorem sum_transfer : sum G (transfer o) = hopping G o := by
  rw [sum,Fintype.sum_prod_type]
  rfl

theorem sum_gen_adj : (sum G (gen o))ᴴ = -sum G (gen o) := by
  simp only [sum,Matrix.conjTranspose_sum,gen_adj,Finset.sum_neg_distrib]

theorem D_sum_gen : bracket (doublons o) (sum G (gen o)) = sum G (excite o) := by
  rw [sum,sum,bracket_sum]
  exact Finset.sum_congr rfl fun e _ => D_gen o (G.ne _ _)

theorem N_sum_gen : Commute (N o true + N o false) (sum G (gen o)) :=
  Commute.sum_right _ _ _ fun e _ => (N_gen o e.1 (tip G e) true).add_left (N_gen o _ _ false)

theorem sum_rest : sum G (rest o) = hopping G o - sum G (excite o) := by
  rw [← sum_transfer]
  simp only [sum,rest,Finset.sum_sub_distrib]

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

variable {L : ℕ} (he : Even (L+3))
abbrev Bond (L : ℕ) := Edge (Site L)

def fan (x : Site L) : Finset (Bond L) := Finset.univ.image fun a : Bool × Bool =>
  (if a.2 then x else x - project L (step a.1),a.1)

theorem fan_bound (x : Site L) : (fan x).card ≤ 4 := by
  refine Finset.card_image_le.trans ?_
  simp

theorem fan_start (e : Bond L) : e ∈ fan e.1 :=
  Finset.mem_image.mpr ⟨(e.2,true),Finset.mem_univ _,rfl⟩

theorem fan_end (e : Bond L) : e ∈ fan (tip (squareBox he) e) := by
  refine Finset.mem_image.mpr ⟨(e.2,false),Finset.mem_univ _,?_⟩
  simp [tip,squareBox]

def near (e : Bond L) := fan e.1 ∪ fan (tip (squareBox he) e)

theorem near_self (e : Bond L) : e ∈ near he e :=
  Finset.mem_union_left _ (fan_start e)

theorem near_bound (e : Bond L) : (near he e).card ≤ 8 :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add (fan_bound _) (fan_bound _))

variable {o' : Ordering (Site L)}
theorem far {e f : Bond L} (h : f ∉ near he e) {A B : Operator (Site L)}
    (ha : Built o' e.1 (tip (squareBox he) e) A)
    (hb : Built o' f.1 (tip (squareBox he) f) B) : Commute A B := by
  apply ha.comm hb
  · intro eq
    exact h (Finset.mem_union_left _ (eq.symm ▸ fan_start f))
  · intro eq
    exact h (Finset.mem_union_left _ (eq.symm ▸ fan_end he f))
  · intro eq
    exact h (Finset.mem_union_right _ (eq.symm ▸ fan_start f))
  · intro eq
    exact h (Finset.mem_union_right _ (eq.symm ▸ fan_end he f))

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange

variable {L : ℕ} (he : Even (L+3)) (o : Ordering (Site L))
local notation "G" => squareBox he
local notation "Y" => Site L

abbrev term (A : Y → Y → Operator Y) (e : Bond L) := A e.1 (tip G e)

theorem bracket_bonds (A B : Y → Y → Operator Y)
    (ha : ∀ i j, Built o i j (A i j)) (hb : ∀ i j, Built o i j (B i j)) :
    bracket (sum G A) (sum G B) = ∑ e, ∑ f ∈ near he e,
      bracket (term he A e) (term he B f) := by
  rw [sum,sum,sum_bracket]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [bracket_sum]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro f _ hf
  exact sub_eq_zero.mpr (far he hf (ha _ _) (hb _ _)).eq

theorem bracket_three (A B C : Y → Y → Operator Y)
    (ha : ∀ i j, Built o i j (A i j)) (hb : ∀ i j, Built o i j (B i j))
    (hc : ∀ i j, Built o i j (C i j)) (e f : Bond L) :
    bracket (bracket (term he A e) (term he B f)) (sum G C) =
      ∑ g ∈ near he e ∪ near he f, bracket (bracket (term he A e) (term he B f)) (term he C g) := by
  rw [sum,bracket_sum]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro g _ hg
  rw [Finset.mem_union,not_or] at hg
  have h := far he hg.1 (ha _ _) (hc _ _)
  have k := far he hg.2 (hb _ _) (hc _ _)
  exact sub_eq_zero.mpr ((h.mul_left k).sub_left (k.mul_left h)).eq

theorem double_bound (A : Y → Y → Operator Y)
    (ha : ∀ i j, Built o i j (A i j)) (hn : ∀ i j, ‖A i j‖ ≤ 8) :
    ‖bracket (bracket (sum G A) (sum G (gen o))) (sum G (gen o))‖ ≤
      524288 * (Fintype.card Y:ℝ) := by
  have h1 (e f : Bond L) :
      ‖bracket (bracket (term he A e) (term he (gen o) f)) (sum G (gen o))‖ ≤ 32768 := by
    rw [bracket_three he o A (gen o) (gen o) ha (gen_built o) (gen_built o)]
    have hc : ((near he e ∪ near he f).card:ℝ) ≤ 16 := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add (near_bound he e) (near_bound he f))
    refine (Bound.sum _ _ (r:=2048) ?_).trans (by linarith)
    intro g _
    exact (Bound.comm (Bound.comm (hn _ _) (gen_norm o _ _)) (gen_norm o _ _)).trans_eq (by norm_num)
  rw [bracket_bonds he o A (gen o) ha (gen_built o),sum_bracket]
  refine (Bound.sum _ _ (r:=262144) ?_).trans_eq ?_
  · intro e _
    rw [sum_bracket]
    have hc : ((near he e).card:ℝ) ≤ 8 := by exact_mod_cast near_bound he e
    exact (Bound.sum _ _ (fun f _ => h1 e f)).trans (by linarith)
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_bool]
  push_cast
  ring

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

theorem mass_proj {P : Operator X} (ψ : Ket X) (ha : Pᴴ = P) (hp : P*P=P) :
    mass (P *ᵥ ψ) = (ev ψ P).re := by
  have h := ev_square ψ P
  rw [ha,hp] at h
  rw [h,Complex.ofReal_re]

theorem proj_nn {P : Operator X} (ψ : Ket X) (ha : Pᴴ = P) (hp : P*P=P) :
    0 ≤ (ev ψ P).re := (mass_nonneg _).trans_eq (mass_proj ψ ha hp)

theorem two_bad (ψ : Ket X) (i j : X) : 0 ≤ (ev ψ (bad i * bad j)).re := by
  apply proj_nn
  · rw [Matrix.conjTranspose_mul,bad_adj,bad_adj,(bad_comm j i).eq]
  rw [← mul_assoc,mul_assoc _ (bad j),(bad_comm j i).eq,← mul_assoc,bad_sq,mul_assoc,bad_sq]

theorem miss (ψ : Ket X) (i j : X) :
    mass ((1-active i j) *ᵥ ψ) ≤ (ev ψ (bad i)).re + (ev ψ (bad j)).re := by
  have ha : (1-active i j)ᴴ = 1 - active i j := by simp [active_adj]
  have hp : (1-active i j) * (1-active i j) = 1-active i j := by
    simp [sub_mul,mul_sub,active_sq]
  have he : 1 - active i j = bad i + bad j - bad i * bad j := by
    unfold active good
    noncomm_ring
  rw [mass_proj ψ ha hp,he,ev_sub,ev_add,Complex.sub_re,Complex.add_re]
  exact sub_le_self _ (two_bad ψ i j)

theorem rest_bound (ψ : Ket X) {i j : X} (h : i ≠ j) :
    ‖ev ψ (rest o i j)‖ ≤ 4 * ((ev ψ (bad i)).re + (ev ψ (bad j)).re) := by
  have he := ev_post ψ (1-active i j) (transfer o i j)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,active_adj,← rest_eq o h] at he
  rw [← he]
  exact (Bound.expectation _ _).trans (mul_le_mul (transfer_norm o i j) (miss ψ i j)
    (mass_nonneg _) (by norm_num))

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange

variable {L : ℕ} (he : Even (L+3)) (o : Ordering (Site L))
local notation "G" => squareBox he
local notation "Y" => Site L


theorem endpoints (f : Y → ℝ) :
    ∑ e : Bond L, (f e.1 + f (tip G e)) = 4 * ∑ i, f i := by
  have ht (a : Bool) : ∑ i : Y, f ((squareBox he).next i a) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight (project L (step a))) f
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [tip,Finset.sum_add_distrib,ht,Fintype.sum_bool]
  ring

theorem rest_total {ψ : Ket Y} (hn : mass ψ = 1) (hh : Half o ψ) :
    ‖ev ψ (hopping G o - sum G (excite o))‖ ≤ 32 * (ev ψ (doublons o)).re := by
  have hd := congrArg Complex.re (Half.defect_total o hh hn)
  simp only [Complex.re_sum,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero] at hd
  rw [← sum_rest,sum,ev_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun e _ =>
    rest_bound o ψ ((squareBox he).ne e.1 e.2))).trans_eq ?_)
  rw [← Finset.mul_sum,endpoints he (fun i => (ev ψ (bad i)).re),hd]
  ring

end Exchange
end Hubbard.Electron
