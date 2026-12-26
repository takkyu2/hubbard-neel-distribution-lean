module

public import Hubbard.Halo
public import Hubbard.Signed
public import Hubbard.Sandwich
public import Hubbard.Cube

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
open Support Exchange Signed
variable {m : ℕ}

/-- Fix the same enumeration of all sign assignments in the abstract
and concrete site types, as for the configurations in XY.Model. -/
instance (priority := high) signsFintype (X : Type) [Fintype X] (m : ℕ) :
    Fintype (Signs X m) := Pi.instFintype

abbrev Family (X : Type) [Fintype X] := Signs X m → Operator X

def Agree (T : Finset X) (s r : Signs X m) : Prop :=
  ∀ i ∈ T, ∀ (a : Bool) (l : Fin m), s l (i,a) = r l (i,a)

def Reads (T : Finset X) (A : Family (m:=m) X) : Prop :=
  ∀ s r, Agree T s r → A s = A r

def Query (b : Signs X m → Mask X) : Prop :=
  (∀ s p, |b s p| = 1) ∧
    ∀ (s r) (i : X), (∀ (a : Bool) (l : Fin m), s l (i,a) = r l (i,a)) →
      ∀ a, b s (i,a) = b r (i,a)

def Same (Y : Finset X) (b c : Signs X m → Mask X) : Prop :=
  ∀ s i, i ∉ Y → ∀ a, b s (i,a) = c s (i,a)

omit [Fintype X] in
theorem plain : Query (fun _ : Signs X m => (1 : Mask X)) :=
  ⟨fun _ _ => abs_one,fun _ _ _ _ _ => rfl⟩

omit [Fintype X] in
theorem read_mode (l : Fin m) (k : Signs X m) : Query (fun s => schedule (k*s) l) := by
  refine ⟨fun _ _ => schedule_abs ..,fun s r i h a => ?_⟩
  simp only [schedule,Pi.mul_apply,h a l]

omit [Fintype X] in
theorem bare (l : Fin m) : Query (fun s : Signs X m => schedule s l) := by
  simpa using read_mode (X:=X) l 1

omit [Fintype X] in
theorem same_out {Y : Finset X} {k : Signs X m}
    (hk : ∀ i ∉ Y, ∀ a l, k l (i,a) = 1) (l : Fin m) :
    Same Y (fun s => schedule (k*s) l) (fun s => schedule s l) := by
  intro s i hi a
  simp only [schedule,Pi.mul_apply,hk i hi,one_mul]

variable {L : ℕ} (he : Even (L+3))
def Level (Y : Finset (Site L)) (n : ℕ) (A : Family (m:=m) (Site L)) : Prop :=
  ∃ T : Finset (Site L), Y ⊆ T ∧ T.card ≤ Y.card+n ∧ T ⊆ Halo.grow Y n ∧ Reads T A ∧
    ∀ s, In (spinOrder _) T (act (shiba (squareBox he) (spinOrder _)) (A s))

theorem level_const {A : Operator (Site L)} {Y : Finset (Site L)}
    (ha : In (spinOrder _) Y (act (shiba (squareBox he) (spinOrder _)) A)) :
    Level (m:=m) he Y 0 (fun _ => A) :=
  ⟨Y,Finset.Subset.refl _,le_rfl,Halo.self _ _,fun _ _ _ => rfl,fun _ => ha⟩

theorem level_one (Y : Finset (Site L)) : Level (m:=m) he Y 0 1 := by
  apply level_const (A:=1)
  rw [(shiba_gate ..).one]
  exact identity _ _

variable {b c : Signs (Site L) m → Mask (Site L)}
    {Y T : Finset (Site L)} {A : Family (m:=m) (Site L)} {n : ℕ} (t u e : ℝ)

def kernel (b : Signs X m → Mask X) (G : Lattice X) (s : Signs X m) := drive G t u e (b s)

def piece (b c : Signs (Site L) m → Mask (Site L)) (A : Family (m:=m) (Site L))
    (p : Bond L) (s : Signs (Site L) m) :=
  Signed.block t u (squareBox he) (b s) (c s) p.1 (tip (squareBox he) p) (A s)

theorem local_sum (hbc : Same Y b c) (hy : Y ⊆ T)
    (ha : ∀ s, In (spinOrder _) T (act (shiba (squareBox he) (spinOrder _)) (A s))) :
    Circuit.pair (kernel t u e b (squareBox he)) (kernel t u e c (squareBox he)) A =
      ∑ p ∈ touch he T, piece he t u b c A p := by
  funext s
  rw [Finset.sum_apply]
  exact restrict_sum t u e he (b:=b s) (c:=c s)
    (fun i hi => hbc s _ fun h => hi (hy h)) (ha s)

theorem level_step (hb : Query b) (hc : Query c) (hy : Y ⊆ T)
    (ht : T.card ≤ Y.card+n) (hg : T ⊆ Halo.grow Y n) (hr : Reads T A)
    (ha : ∀ s, In (spinOrder _) T (act (shiba (squareBox he) (spinOrder _)) (A s)))
    {p : Bond L} (hp : p ∈ touch he T) :
    Level he Y (n+1) (piece he t u b c A p) := by
  obtain ⟨S,hT,hi,hj,hs,hs'⟩ := Halo.enlarge he hg hp
  refine ⟨S,hy.trans hT,by omega,hs',?_,?_⟩
  · intro s r h
    have heq := hr s r (fun i hm => h i (hT hm))
    rw [piece,piece,heq,Signed.block,Signed.block,
      bond_congr _ _ _ (b s) _ _ (hb.2 s r p.1 (h _ hi)),
      bond_congr _ _ _ (c s) _ _ (hc.2 s r p.1 (h _ hi))]
  intro s
  exact block_in _ _ _ _ _ hi hj ((ha s).mono hT)

theorem piece_le (hb : Query b) (hc : Query c) (A : Family (m:=m) (Site L)) (p : Bond L) :
    ‖piece he t u b c A p‖ ≤ 2*(4*|t|+|u|)*‖A‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s => ?_
  exact (block_le _ _ _ (hb.1 s) (hc.1 s) _ _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm A s) (by positivity))

def size_rate (Y : Finset X) (t u : ℝ) := rate t u * (Y.card+1)

omit [Fintype X] in
theorem size_rate_nonneg (Y : Finset X) : 0 ≤ size_rate Y t u := by
  unfold size_rate rate
  positivity

theorem pair_step (hb : Query b) (hc : Query c) (hbc : Same Y b c) :
    Circuit.Step (Level he Y) (Circuit.pair (kernel t u e b (squareBox he))
      (kernel t u e c (squareBox he))) (size_rate Y t u) := by
  intro F _ _ n A hA ψ C hC hψ
  obtain ⟨T,hy,ht,hg,hr,ha⟩ := hA
  rw [local_sum he t u e hbc hy ha,map_sum]
  have hu (p) (hp : p ∈ touch he T) :
      ‖ψ (piece he t u b c A p)‖ ≤ C*(2*(4*|t|+|u|)*‖A‖) :=
    (hψ _ (level_step he t u hb hc hy ht hg hr ha hp)).trans
      (mul_le_mul_of_nonneg_left (piece_le he t u hb hc A p) hC)
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum hu).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hcard : ((touch he T).card : ℝ) ≤ ((Y.card:ℝ)+1)*(n+1)*4 := by
    have h1 : (touch he T).card ≤ (Y.card+1)*(n+1)*4 :=
      (touch_le he T).trans (Nat.mul_le_mul_right 4 (ht.trans (by nlinarith)))
    exact_mod_cast h1
  refine (mul_le_mul_of_nonneg_right hcard (by positivity :
    0 ≤ C*(2*(4*|t|+|u|)*‖A‖))).trans_eq ?_
  unfold size_rate rate
  ring

end Cube
end Record
end Hubbard.Electron
