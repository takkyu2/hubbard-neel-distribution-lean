module

public import Hubbard.Pieces
public import Hubbard.Halo
public import Hubbard.Sandwich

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

namespace Signal
open Support Exchange Flip Pieces
variable {S J : Type} [CommGroup S] (F : J → Bank S) {L : ℕ} (he : Even (L+3))
    (Y : Finset (Site L)) (d m : ℕ)

def Width {E : Type} (n : ℕ) (A : S → E) : Prop :=
  ∃ T : Finset J, T.card ≤ n ∧ ∀ j ∉ T, ∀ l s, A ((F j).k l*s) = A s

def Admissible (b : S → Field (Site L)) : Prop :=
  (∀ s p, ‖b s p‖ = 1) ∧
  (∀ i, Width F 1 (fun s => fun a => b s (i,a))) ∧
  (∀ i ∈ Halo.grow Y d, ∀ s t a, b s (i,a) = b t (i,a))

def Layer (n : ℕ) (A : S → Operator (Site L)) : Prop :=
  (∃ T : Finset (Site L), T.card ≤ m+n ∧ T ⊆ Halo.grow Y n ∧
    ∀ s, In (spinOrder _) T (act (shiba (squareBox he) (spinOrder _)) (A s))) ∧
  Width F n A ∧ (n ≤ d → ∀ s t, A s = A t)

variable {F he Y d m} {n : ℕ} {A : S → Operator (Site L)} {b : S → Field (Site L)}
  (t u e : ℝ)

theorem Layer.atom (h : Layer F he Y d m n A) :
    Atom (fun i => Bank.op (Operator (Site L)) (F i)) d n A := by
  obtain ⟨_,⟨T,ht,hr⟩,ha⟩ := h
  exact ⟨⟨T,ht,fun i hi => signal_leaves _ _ (hr i hi)⟩,ha⟩

theorem Layer.start {V : Operator (Site L)} {T : Finset (Site L)}
    (h : In (spinOrder _) T (act (shiba (squareBox he) (spinOrder _)) V))
    (ht : T.card ≤ m) (hy : T ⊆ Y) : Layer F he Y d m 0 (fun _ => V) :=
  ⟨⟨T,ht,hy.trans (Halo.self _ _),fun _ => h⟩,⟨∅,by simp,fun _ _ _ _ => rfl⟩,fun _ _ _ => rfl⟩

def piece (he : Even (L+3)) (b : S → Field (Site L)) (A : S → Operator (Site L))
    (p : Bond L) (s : S) :=
  Pieces.block t u (squareBox he) (b s) (b s) p.1 (tip (squareBox he) p) (A s)

theorem layer_step (hb : Admissible F Y d b) {T : Finset (Site L)}
    (ht : T.card ≤ m+n) (hg : T ⊆ Halo.grow Y n)
    (ha : ∀ s, In (spinOrder _) T (act (shiba (squareBox he) (spinOrder _)) (A s)))
    (hw : Width F n A) (hc : n ≤ d → ∀ s t, A s = A t)
    {p : Bond L} (hp : p ∈ touch he T) :
    Layer F he Y d m (n+1) (piece t u he b A p) := by
  obtain ⟨V,hT,hi,hj,hs,hs'⟩ := Halo.enlarge he hg hp
  refine ⟨⟨V,by omega,hs',fun s => block_in _ _ _ _ _ hi hj ((ha s).mono hT)⟩,?_,?_⟩
  · obtain ⟨R,hR,h1⟩ := hw
    obtain ⟨N,hN,h2⟩ := hb.2.1 p.1
    refine ⟨R ∪ N,(Finset.card_union_le ..).trans (Nat.add_le_add hR hN),?_⟩
    intro j h l a
    have hh := congrFun (h2 j (fun hv => h (Finset.mem_union_right _ hv)) l a)
    rw [piece,piece,h1 j (fun hv => h (Finset.mem_union_left _ hv)) l a,
      Pieces.block,Pieces.block,bond_congr _ _ _ (b _) _ _ hh]
  intro hd s a
  have hh := hb.2.2 p.1 (Halo.grow_mono Y hd (hs' hi)) s a
  rw [piece,piece,hc (by omega) s a,Pieces.block,Pieces.block,bond_congr _ _ _ (b s) _ _ hh]


def base (he : Even (L+3)) (b : S → Field (Site L)) (s : S) :=
  tilt (squareBox he) t u e (b s)

def linkMap (he : Even (L+3)) (b : S → Field (Site L)) [Fintype S] :=
  Motion.adjoint (base t u e he b)

variable [Fintype S]
omit [CommGroup S] in
theorem link_sum {T : Finset (Site L)}
    (ha : ∀ s, In (spinOrder _) T (act (shiba (squareBox he) (spinOrder _)) (A s))) :
    linkMap t u e he b A = ∑ p ∈ touch he T, piece t u he b A p := by
  funext s
  rw [Finset.sum_apply]
  exact restrict_sum t u e he (b:=b s) (c:=b s) (fun _ _ _ => rfl) (ha s)

theorem piece_le (hb : Admissible F Y d b) (A : S → Operator (Site L)) (p : Bond L) :
    ‖piece t u he b A p‖ ≤ 2*(4*|t|+|u|)*‖A‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s => ?_
  exact (block_le _ _ _ (hb.1 s) (hb.1 s) _ _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm A s) (by positivity))

theorem link_step (hb : Admissible F Y d b) :
    Circuit.Step (Layer F he Y d m) (linkMap t u e he b) (rate t u * (m+1)) := by
  intro E _ _ n A hA ψ C hC hψ
  obtain ⟨⟨T,ht,hg,ha⟩,hw,hz⟩ := hA
  rw [link_sum t u e ha,map_sum]
  have hu (p) (hp : p ∈ touch he T) :
      ‖ψ (piece t u he b A p)‖ ≤ C*(2*(4*|t|+|u|)*‖A‖) :=
    (hψ _ (layer_step t u hb ht hg ha hw hz hp)).trans
      (mul_le_mul_of_nonneg_left (piece_le t u hb A p) hC)
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum hu).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hcard : ((touch he T).card : ℝ) ≤ ((m:ℝ)+1)*(n+1)*4 := by
    have h1 : (touch he T).card ≤ (m+1)*(n+1)*4 :=
      (touch_le he T).trans (Nat.mul_le_mul_right 4 (ht.trans (by nlinarith)))
    exact_mod_cast h1
  refine (mul_le_mul_of_nonneg_right hcard (by positivity :
    0 ≤ C*(2*(4*|t|+|u|)*‖A‖))).trans_eq ?_
  unfold rate
  ring

end Signal
end Record
end Hubbard.Electron
