module

public import Hubbard.Euler

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix

namespace Hubbard.Fermion

variable {M : Type} [Fintype M]

variable (o p : Order M)

/-- Compare two orderings by the parity of the inversions on occupied modes. -/
def invBit (i j : M) (a b : Bool) : ℂ :=
  if o i < o j ∧ p j < p i ∧ a = true ∧ b = true then -1 else 1

def orient (σ : Config M) := ∏ i, ∏ j, invBit o p i j (σ i) (σ j)

omit [Fintype M] in
theorem invBit_sq (i j : M) (a b : Bool) : invBit o p i j a b * invBit o p i j a b = 1 := by
  unfold invBit
  split <;> simp

theorem orient_sign : Signs (orient o p) := by
  intro σ
  simp only [orient,← Finset.prod_mul_distrib,invBit_sq,Finset.prod_const_one]

omit [Fintype M] in
theorem invBit_flip (σ : Config M) (i j k : M) (b : Bool) :
    invBit o p j k (Function.update σ i b j) (Function.update σ i b k) *
      invBit o p j k (Function.update σ i (!b) j) (Function.update σ i (!b) k) =
    (if j=i then invBit o p i k true (σ k) else 1) *
    (if k=i then invBit o p j i (σ j) true else 1) := by
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k; simp [invBit]
    cases b <;> simp [invBit,hk]
  by_cases hk : k = i
  · subst k
    cases b <;> simp [invBit,hj]
  simp [hj,hk,invBit_sq]

omit [Fintype M] in
theorem invBit_order (σ : Config M) (i j : M) :
    invBit o p i j true (σ j) * invBit o p j i (σ j) true =
      (if σ j then before o i j else 1) * (if σ j then before p i j else 1) := by
  by_cases h : i = j
  · subst j; simp [invBit,before_self]
  rcases lt_or_gt_of_ne (o.injective.ne h) with ha|ha <;>
    rcases lt_or_gt_of_ne (p.injective.ne h) with hb|hb <;> cases σ j <;>
      simp [invBit,before,ha,hb,not_lt.mpr ha.le,not_lt.mpr hb.le]

theorem orient_flip (σ : Config M) (i : M) (b : Bool) :
    orient o p (Function.update σ i b) * orient o p (Function.update σ i (!b)) =
    wavePhase (before o i) σ * wavePhase (before p i) σ := by
  simp only [orient,← Finset.prod_mul_distrib,invBit_flip]
  simp only [Finset.prod_mul_distrib]
  have h (j : M) : ∏ k, (if j=i then invBit o p i k true (σ k) else 1) =
      if j=i then ∏ k, invBit o p i k true (σ k) else 1 := by split <;> simp_all
  simp only [h,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  simp only [wavePhase,← Finset.prod_mul_distrib,invBit_order]

end Hubbard.Fermion

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix

namespace Hubbard.Fermion

variable {M : Type} [Fintype M]

variable (o p : Order M)

def reorder : Op M := Matrix.diagonal (orient o p)

theorem reorder_adj : (reorder o p)ᴴ = reorder o p := by
  ext i j : 1
  rw [Matrix.conjTranspose_apply,Complex.star_def]
  by_cases h : i = j
  · subst j; simp [reorder,(orient_sign o p).real]
  simp [reorder,h,Ne.symm h]

theorem reorder_gate : IsGate (reorder o p) := by
  rw [IsGate,reorder_adj,reorder,Matrix.diagonal_mul_diagonal]
  simp only [orient_sign o p _,Matrix.diagonal_one]

theorem reorder_c (i : M) (b : Bool) : act (reorder o p) (c o i b) = c p i b := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [act,reorder_adj,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,reorder,Matrix.mulVec_diagonal,
    c_action,Matrix.mulVec_diagonal,c_action]
  split
  · rename_i he
    have hh := orient_flip o p σ i b
    rw [← he,Function.update_eq_self,he] at hh
    calc
      _ = (orient o p σ * orient o p (Function.update σ i (!b))) *
          wavePhase (before o i) σ * ψ (Function.update σ i (!b)) := by ring
      _ = _ := by rw [hh,mul_right_comm _ _ (wavePhase _ _),(before_sign o i).wave σ,one_mul]
  exact mul_zero _

def permute (e : Config M ≃ Config M) : Op M :=
  Matrix.of fun σ τ => if e σ = τ then 1 else 0

theorem permute_action (e : Config M ≃ Config M) (ψ : Wave M) (σ : Config M) :
    (permute e *ᵥ ψ) σ = ψ (e σ) := by
  simp [permute,Matrix.mulVec,dotProduct]

theorem permute_adj (e : Config M ≃ Config M) : (permute e)ᴴ = permute e.symm := by
  ext i j : 1
  simp [permute,Matrix.conjTranspose_apply,apply_ite (star : ℂ → ℂ),Equiv.symm_apply_eq]
  simp [eq_comm]

theorem permute_gate (e : Config M ≃ Config M) : IsGate (permute e) := by
  rw [IsGate,permute_adj]
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [← Matrix.mulVec_mulVec,permute_action,permute_action,Equiv.apply_symm_apply,Matrix.one_mulVec]

def moveModes (f : M ≃ M) : Config M ≃ Config M where
  toFun σ := σ ∘ f
  invFun σ := σ ∘ f.symm
  left_inv σ := by funext x; simp
  right_inv σ := by funext x; simp

variable (f : M ≃ M)
def pulled : Order M := f.toEmbedding.trans o

omit [Fintype M] in
theorem move_update (σ : Config M) (i : M) (b : Bool) :
    (moveModes f) (Function.update σ (f i) b) = Function.update (moveModes f σ) i b := by
  funext j
  by_cases h : j=i
  · subst j; simp [moveModes]
  simp [moveModes,h]

theorem move_c (i : M) (b : Bool) :
    act (permute (moveModes f)) (c o (f i) b) = c (pulled o f) i b := by
  have he : c o (f i) b * permute (moveModes f) =
      permute (moveModes f) * c (pulled o f) i b := by
    apply Matrix.ext_iff_mulVec.mpr
    intro ψ
    funext σ
    have hh : wavePhase (before o (f i)) σ = wavePhase (before (pulled o f) i) (moveModes f σ) :=
      (Equiv.prod_comp f (fun j => if σ j then before o (f i) j else 1)).symm
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,c_action,permute_action,permute_action,
      c_action,hh,move_update]
    rfl
  rw [act,mul_assoc,he,← mul_assoc,show _ = (1:Op M) from permute_gate _,one_mul]

theorem transform (o p : Order M) (f : M ≃ M) : ∃ U : Op M, IsGate U ∧
    ∀ i b, act U (c o (f i) b) = c p i b := by
  refine ⟨_,(permute_gate (moveModes f)).mul (reorder_gate (pulled o f) p),fun i b => ?_⟩
  rw [Electron.act_chain,move_c,reorder_c]

end Hubbard.Fermion

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

structure Moved (o p : Ordering X) (f : X ≃ X) (U : Operator X) : Prop where
  gate : IsGate U
  letter : ∀ i s b, act U (c o (f i,s) b) = c p (i,s) b

def Lattice.Sym (G : Lattice X) (f : X ≃ X) := ∀ i a, G.next (f i) a = f (G.next i a)

theorem moved (o p : Ordering X) (f : X ≃ X) : ∃ U, Moved o p f U := by
  obtain ⟨U,hU,hc⟩ := transform o p (f.prodCongr (Equiv.refl Bool))
  exact ⟨U,hU,fun i s b => hc (i,s) b⟩

omit [Fintype X] in
theorem Lattice.Sym.refl (G : Lattice X) : G.Sym (Equiv.refl X) := fun _ _ => rfl

theorem square_sym {L : ℕ} (he : Even (L+3)) (x : Site L) :
    (squareBox he).Sym (Equiv.addLeft x) := by
  intro i a
  exact add_assoc _ _ _

variable {o p : Ordering X} {f : X ≃ X} {U : Operator X} {G : Lattice X} {ψ : Ket X}
variable (h : Moved o p f U)
include h

theorem Moved.bilin (i j : X) (s a : Bool) :
    act U (bilinear o (f i) s (f j) a) = bilinear p i s j a := by
  rw [bilinear,h.gate.act_mul,create,destroy,h.letter,h.letter]
  rfl

theorem Moved.num (i : X) (s : Bool) : act U (n o (f i) s) = n p i s :=
  h.bilin i i s s

theorem Moved.spin (i : X) (b : Bool) :
    act U (if b then plus o (f i) else minus o (f i)) = if b then plus p i else minus p i := by
  cases b <;> simp only [plus,minus,h.bilin,ite_true,Bool.false_eq_true,ite_false]

theorem Moved.z (i : X) : act U (sz o (f i)) = sz p i := by
  simp only [sz,act_smul,act_sub,h.num]

theorem Moved.totalN (s : Bool) : act U (N o s) = N p s := by
  rw [N,← Equiv.sum_comp f (fun i => n o i s),act_sum]
  simp only [h.num,N]

theorem Moved.charge : act U (doublons o) = doublons p := by
  rw [doublons,← Equiv.sum_comp f (fun i => n o i true * n o i false),act_sum]
  simp only [h.gate.act_mul,h.num,doublons]

theorem Moved.hop (hg : G.Sym f) : act U (hopping G o) = hopping G p := by
  rw [hopping,← Equiv.sum_comp f (fun i => ∑ a, ∑ s, link o i (G.next i a) s)]
  simp only [act_sum,hg _,link,act_add,h.bilin,hopping]

theorem Moved.ham (hg : G.Sym f) (t u : ℝ) : act U (H G o t u) = H G p t u := by
  rw [H,act_add,act_smul,act_smul,h.charge,h.hop hg,H]

theorem Moved.half (ψ : Ket X) : Half o (U *ᵥ ψ) ↔ Half p ψ := by
  rw [Half,Gate.eigen h.gate,act_add,h.totalN,h.totalN,Half]

theorem Moved.energy (hg : G.Sym f) (t u : ℝ) (ψ : Ket X) :
    Electron.energy G o t u (U *ᵥ ψ) = Electron.energy G p t u ψ := by
  rw [Electron.energy,Electron.energy,ev_post]
  exact congrArg (fun A => (ev ψ A).re) (h.ham hg t u)

theorem Moved.ground (hg : G.Sym f) (t u : ℝ) (ψ : Ket X) :
    Ground G o t u (U *ᵥ ψ) ↔ Ground G p t u ψ := by
  simp only [Ground,act_norm h.gate,h.half,h.energy hg]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro hh φ hn hf
    have he := hh (U *ᵥ φ) ((act_norm h.gate φ).trans hn) ((h.half φ).mpr hf)
    rwa [h.energy hg] at he
  intro hh φ hn hf
  have hr := Gate.undo h.gate φ
  have he := hh (Uᴴ *ᵥ φ) ((act_norm h.gate.adj φ).trans hn)
    ((h.half _).mp (by rwa [hr]))
  rwa [← h.energy hg t u (Uᴴ *ᵥ φ),hr] at he

end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

variable {o p : Ordering X} {f : X ≃ X} {U : Operator X} {G : Lattice X} {ψ : Ket X}
variable (h : Moved o p f U)
include h

theorem Moved.spinTotal : act U (TotalPlus o) = TotalPlus p ∧ act U (TotalMinus o) = TotalMinus p := by
  constructor
  · rw [TotalPlus,← Equiv.sum_comp f (plus o),act_sum]
    simp only [TotalPlus,plus,h.bilin]
  rw [TotalMinus,← Equiv.sum_comp f (minus o),act_sum]
  simp only [TotalMinus,minus,h.bilin]

theorem Moved.singlet (ψ : Ket X) : Singlet o (U *ᵥ ψ) ↔ Singlet p ψ := by
  have he (A : Operator X) : A *ᵥ (U *ᵥ ψ) = 0 ↔ act U A *ᵥ ψ = 0 := by
    simpa only [zero_smul] using Gate.eigen h.gate A ψ 0
  rw [Singlet,he,he,h.spinTotal.1,h.spinTotal.2,Singlet]

omit h in
theorem Ground.basis {t u : ℝ} (hψ : Ground G o t u ψ) (p : Ordering X) :
    ∃ (φ : Ket X) (V : Operator X), Ground G p t u φ ∧
      Moved o p (Equiv.refl _) V ∧ V *ᵥ φ = ψ := by
  obtain ⟨V,hV⟩ := moved o p (Equiv.refl _)
  have he := Gate.undo hV.gate ψ
  exact ⟨Vᴴ *ᵥ ψ,V,(hV.ground (.refl G) _ _ _).mp (by rwa [he]),hV,he⟩

omit h in
theorem Ground.any_singlet {t u : ℝ} (hψ : Ground G o t u ψ)
    (he : Even (Fintype.card X)) (hc : G.Connected) (ht : 0 < t) (hu : 0 < u) (m : Matching G) :
    Singlet o ψ := by
  obtain ⟨φ,V,hφ,hV,rfl⟩ := hψ.basis (spinOrder X)
  exact (hV.singlet _).mpr (hφ.repulsive_singlet he hc ht hu m)

omit h in
theorem Ground.any_unique {t u : ℝ} (hψ : Ground G o t u ψ)
    (he : Even (Fintype.card X)) (hc : G.Connected) (ht : 0 < t) (hu : 0 < u) (m : Matching G)
    {φ} (hφ : Ground G o t u φ) : ∃ z : ℂ, φ = z • ψ := by
  obtain ⟨η,V,hη,hV,rfl⟩ := hψ.basis (spinOrder X)
  have hh := Gate.undo hV.gate φ
  obtain ⟨z,hz⟩ := hη.repulsive_unique he hc ht hu m
    ((hV.ground (.refl G) t u (Vᴴ *ᵥ φ)).mp (by rwa [hh]))
  rw [hz,Matrix.mulVec_smul] at hh
  exact ⟨z,hh.symm⟩

theorem Moved.expect (hg : G.Sym f) {t u : ℝ} (hψ : Ground G p t u ψ)
    (he : Even (Fintype.card X)) (hc : G.Connected) (ht : 0 < t) (hu : 0 < u) (m : Matching G)
    {φ} (hφ : Ground G o t u φ) (A : Operator X) : ev φ A = ev ψ (act U A) := by
  have hk := (h.ground hg t u ψ).mpr hψ
  rw [hk.agree hφ (hk.any_unique he hc ht hu m hφ),ev_post]
  rfl

end Hubbard.Electron
