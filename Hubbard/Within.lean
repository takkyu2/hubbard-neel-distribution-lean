module

public import Hubbard.Long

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
open Cube.Polynomial
open Support

structure CurrentOn (o : Ordering X) (Y : Finset X) (V : Operator X) : Prop where
  inward : In o Y V
  outward : ∀ {S : Finset X} {Z : Operator X}, Disjoint Y S → In o S Z → Commute Z V
  skew : Vᴴ = -V

variable {o : Ordering X} {Y : Finset X} {I : Type} [Fintype I] {G : Lattice X}
    {x y : X} {V : Operator X} {m : ℕ} {w : ℝ}

theorem CurrentOn.atom {g : List X} (hx : x ∈ Y) (hy : y ∈ Y)
    (hg : ∀ i ∈ g, i ∈ Y ∧ i ≠ x ∧ i ≠ y) :
    CurrentOn o Y (Cube.monomial o x y g) := by
  refine ⟨(Cube.twist_in o hx hy).mul (Cube.diagonal_in o fun j hj => (hg j hj).1),?_,
    Cube.monomial_adj o (fun j hj => (hg j hj).2)⟩
  intro S Z hd hz
  have h (a : X) (ha : a ∈ Y) (s t : Bool) : Commute Z (bilinear o a s a t) :=
    hz a a _ _ (Finset.disjoint_left.mp hd ha) (Finset.disjoint_left.mp hd ha)
  refine Commute.mul_right (((h x hx true false).mul_right (h y hy false true)).sub_right
    ((h y hy true false).mul_right (h x hx false true))) ?_
  unfold Cube.diagonalWord
  apply Commute.list_prod_right
  intro A hA
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hA
  exact (h a (hg a ha).1 true true).sub_right (h a (hg a ha).1 false false)

theorem CurrentOn.sum {f : I → Operator X} (h : ∀ i, CurrentOn o Y (f i))
    (c : I → ℝ) : CurrentOn o Y (∑ i, (c i:ℂ) • f i) := by
  constructor
  · intro a b u v ha hb
    exact Commute.sum_left _ _ _ fun i _ => ((h i).inward a b u v ha hb).smul_left _
  · intro S Z hd hz
    exact Commute.sum_right _ _ _ fun i _ => ((h i).outward hd hz).smul_right _
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    (fun i => (h i).skew),smul_neg,Finset.sum_neg_distrib]

theorem CurrentOn.of_family (h : Cube.FamilyCost G Y m w V) :
    CurrentOn (spinOrder X) Y V := by
  obtain ⟨J,f,x,y,q,l,c,hw,hl,_,_,rfl⟩ := h
  refine CurrentOn.sum (fun i => ?_) c
  obtain ⟨hx,hy,_⟩ := Current.ends G (hw i)
  exact CurrentOn.atom hx hy (hl i)

def part (im : Bool) : ℂ := if im then -Complex.I/2 else 1/2

theorem part_norm (im : Bool) : ‖part im‖ = 1/2 := by
  cases im <;> simp [part]

theorem cc_diagonal (g : List X) : cc (Cube.diagonalWord o g) = Cube.diagonalWord o g := by
  induction g with
  | nil => rw [Cube.diagonal_nil,map_one]
  | cons i l ih => rw [Cube.diagonal_cons,map_mul,ih]; simp [Current.Z,Electron.n,cc_bilinear]

theorem cc_polynomial {S : Set X} (h : Cube.Polynomial o S V m w) :
    cc V = Vᴴ := by
  obtain ⟨J,f,g,c,_,_,rfl⟩ := h
  simp only [map_sum,cc_smul,cc_diagonal,Cube.diagonal_adj,Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul,Complex.star_def]



theorem underlying (G : Lattice X) (im : Bool) {S : Set X}
    (h : Cube.Polynomial (spinOrder X) S V m w) :
    let P := part im • act (shiba G (spinOrder X))ᴴ (Current.twist (spinOrder X) x y * V)
    act (shiba G (spinOrder X))ᴴ
      (Current.twist (spinOrder X) x y * Cube.component im V) = P + cc P := by
  dsimp only
  rw [cc_smul,cc_act,map_mul,cc_twist,cc_polynomial h]
  cases im <;> simp only [part,Cube.component,ite_true,Bool.false_eq_true,ite_false,map_div₀,
    map_neg,Complex.conj_I,map_one,map_ofNat,mul_smul_comm,mul_sub,mul_add,
    act_smul,act_add,act_sub] <;> module

theorem Recovers.scale {L : ℕ} {he : Even (L+3)} {Y : Finset (Site L)}
    {D : Type} {w : Script D} {V : Operator (Site L)} {t u e T b c : ℝ}
    (h : Recovers he Y t u e T w V b c) (z : ℂ) :
    Recovers he Y t u e T w (z • V) (‖z‖*b) (‖z‖*c) := by
  simpa using Recovers.join (fun _ : Unit => z) (fun _ => h)

end Signal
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

namespace Signal
open Cube.Polynomial
open TimedInput

variable {L k H n M : ℕ} {he : Even (L+3)}
    {t e T τ R ε η r d A C ξ b c : ℝ}
    {K : Kit (2*(H*n)) n τ} {Y : Finset (Site L)}
    {V : Operator (Site L)} {D I : Type} [Fintype I] {w : Script D}

local notation "ω" => spinOrder (Site L)
local notation "Λ" => squareBox he
local notation "Wg" => shiba Λ ω

structure Blend (he : Even (L+3)) (Y : Finset (Site L)) (t u e T : ℝ)
    (w : Script D) (V : Operator (Site L)) (b c : ℝ) : Prop where
  valid : CurrentOn ω Y V
  witness : ∃ P, Recovers he Y t u e T w P b c ∧ act (shiba (squareBox he) ω)ᴴ V = P + cc P

variable {u : ℝ}
theorem Blend.mix {f : I → Operator (Site L)} {B E' : I → ℝ}
    (h : ∀ i, Blend he Y t u e T w (f i) (B i) (E' i)) (z : I → ℝ) :
    Blend he Y t u e T w (∑ i, (z i:ℂ) • f i)
      (∑ i, |z i| * B i) (∑ i, |z i| * E' i) := by
  choose P hp heq using fun i => (h i).witness
  refine ⟨CurrentOn.sum (fun i => (h i).valid) z,∑ i, (z i:ℂ) • P i,?_,?_⟩
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using Recovers.join (fun i => (z i:ℂ)) hp
  simp only [act_sum,map_sum,cc_smul,Complex.conj_ofReal,act_smul,heq,smul_add,
    Finset.sum_add_distrib]

theorem Blend.mono (h : Blend he Y t u e T w V b c) {b' c' : ℝ}
    (hb : b ≤ b') (hc : c ≤ c') : Blend he Y t u e T w V b' c' := by
  obtain ⟨P,hP,heq⟩ := h.witness
  exact ⟨h.valid,P,hP.mono hb hc,heq⟩

theorem Blend.neg (h : Blend he Y t u e T w V b c) :
    Blend he Y t u e T w (-V) b c := by
  simpa using Blend.mix (fun _ : Unit => h) (fun _ => -1)

theorem Blend.plan (h : Blend he Y t u e T w V b c)
    {h' B C' : ℝ} (hh : 0 ≤ h') (hr : 2*(h'*b)*Real.exp 1 ≤ r)
    (hb : h'*b < B) (hc : 2*(h'*c) < C') :
    ∃ F, Plan he Y t u e T r B C' w (act Wgᴴ (h' • (Complex.I • V))) F := by
  obtain ⟨P,hP,heq⟩ := h.witness
  have hp := hP.scale (h':ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh] at hp
  have he' : act Wgᴴ (h' • (Complex.I • V)) = pair ((h':ℂ) • P) := by
    rw [← Complex.coe_smul,act_smul,act_smul,heq,pair,cc_smul,Complex.conj_ofReal,
      ← smul_add,smul_comm]
  rw [he']
  exact hp.plan hr hb hc



def term (o : Ordering X) (x y : X) (q : List (Extra X)) (l : List (Phase X)) (im : Bool) :=
  Current.twist o x y * Cube.component im (diagonalFactors o q l)

theorem Setting.parts (he : Even (L+3)) (e : ℝ)
    (s : Setting K k t T R ε η r d)
    {x y : Site L} {q : List (Extra (Site L))} {l : List (Phase (Site L))} {j : ℕ}
    (hy : Y.card ≤ M) (hw : Current.Walk Λ Y x y j)
    (hq : ∀ i ∈ q, i.site ∈ Cube.away Y x y)
    (hl : ∀ i ∈ l, i.site ∈ Cube.away Y x y)
    (hk : 2*q.length ≤ k) (hj : 4*j+1+k ≤ H)
    (ha : SlimList l (η*ε*(τ*1/2))) (hc : amplitude l ≤ ξ) (im : Bool) :
    let B := (q.map Extra.cost).prod
    let C := cap K t T η ξ M
    Blend he Y t 1 e T K.script (term ω x y q l im) (B*labor K t C) (B*miss K t R ε r d C) := by
  let S := Cube.away Y x y
  have heq := expand ω hq hl
  have hp : Cube.Polynomial ω S (q.map (Extra.op ω)).prod k (q.map Extra.cost).prod :=
    (prod (Extra.op ω) Extra.cost 2 q
      (fun i hi => special_cost ω (hq i hi) i.a i.up i.down)).mono hk le_rfl
  have h0 := s.attach he e hy hw hp hj ha (fun i hi => (hl i hi).1) hc
  have h1 := h0.scale (part im)
  rw [part_norm] at h1
  have hQ : 0 ≤ (q.map Extra.cost).prod := hp.nonneg
  obtain ⟨hB,hE⟩ := s.budgets (cap K t T η ξ M)
  have hs := Cube.FamilyCost.attach hw im heq (le_refl _)
  refine ⟨CurrentOn.of_family hs,_,h1.mono ?_ ?_,underlying Λ im heq⟩
  · exact mul_le_of_le_one_left (mul_nonneg hQ hB) (by norm_num)
  exact mul_le_of_le_one_left (mul_nonneg hQ hE) (by norm_num)



/-- The distance parameter uses the number of edges of a walk in the given site set.
The size of the set and the length of the ordinary list are independent. -/
structure Entry (X : Type) where
  x : X
  y : X
  extras : List (Extra X)
  ordinary : List (Phase X)
  im : Bool
  hops : ℕ

def Entry.toOp (o : Ordering X) (v : Entry X) :=
  term o v.x v.y v.extras v.ordinary v.im

def Entry.volume (v : Entry X) := (v.extras.map Extra.cost).prod

structure Entry.Within (G : Lattice X) (Y : Finset X) (k H : ℕ) (θ ξ : ℝ)
    (v : Entry X) : Prop where
  path : Current.Walk G Y v.x v.y v.hops
  sites : ∀ i ∈ v.extras, i.site ∈ Cube.away Y v.x v.y
  sites' : ∀ i ∈ v.ordinary, i.site ∈ Cube.away Y v.x v.y
  short : 2*v.extras.length ≤ k
  length : 4*v.hops+1+k ≤ H
  fine : SlimList v.ordinary θ
  total : amplitude v.ordinary ≤ ξ

def Family (G : Lattice X) (Y : Finset X) (k H : ℕ) (θ ξ A : ℝ) (V : Operator X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → Entry X) (z : I → ℝ),
    (∀ i, (v i).Within G Y k H θ ξ) ∧
    ∑ i, |z i| * (v i).volume ≤ A ∧
    (∑ i, (z i:ℂ) • (v i).toOp (spinOrder X)) = V

theorem Setting.family (he : Even (L+3)) (e : ℝ)
    (s : Setting K k t T R ε η r d) (hy : Y.card ≤ M)
    (h : Family Λ Y k H (η*ε*(τ*1/2)) ξ A V) :
    let C := cap K t T η ξ M
    Blend he Y t 1 e T K.script V (A*labor K t C) (A*miss K t R ε r d C) := by
  obtain ⟨J,f,v,z,hv,hz,rfl⟩ := h
  have hx i := s.parts he e hy (hv i).path (hv i).sites (hv i).sites' (hv i).short (hv i).length
    (hv i).fine (hv i).total (v i).im
  have hm := Blend.mix hx z
  simp only [← mul_assoc,← Finset.sum_mul] at hm
  obtain ⟨hB,hE⟩ := s.budgets (cap K t T η ξ M)
  exact hm.mono (mul_le_mul_of_nonneg_right hz hB) (mul_le_mul_of_nonneg_right hz hE)

end Signal
end Record
end Hubbard.Electron
