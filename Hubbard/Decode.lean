module

public import Hubbard.Transport

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

/-- Auxiliary spin acts on both doublets. The empty/doublet sign is staggered. -/
def liftPlus (G : Lattice X) (o : Ordering X) (i : X) : Operator X :=
  plus o i + (G.sign i:ℂ) • (Delta o i)ᴴ

def liftLetter (G : Lattice X) (o : Ordering X) (i : X) (b : Bool) : Operator X :=
  if b then liftPlus G o i else (liftPlus G o i)ᴴ

def siteOrder (X : Type) [Fintype X] : Ordering X where
  toFun p := 2 * order X p.1 + if p.2 then 0 else 1
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    cases a <;> cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at h ⊢
    all_goals first | exact ⟨(order X).injective (by omega),trivial⟩ | omega

theorem siteOrder_at (i : X) (s : Bool) : siteOrder X (i,s) =
    2 * order X i + if s then 0 else 1 := rfl

theorem adjacent_pair (i : X) (b : Bool) :
    c (siteOrder X) (i,true) true * c (siteOrder X) (i,false) b =
    ladder (i,true) true * ladder (i,false) b := by
  rw [c_mul]
  have hp : before (siteOrder X) (i,false) (i,true) = -1 := by simp [before,siteOrder_at]
  have he (σ : Config (Mode X)) :
      wavePhase (before (siteOrder X) (i,true)) σ *
        wavePhase (before (siteOrder X) (i,false)) σ =
        if σ (i,true) then -1 else 1 := by
    simp only [wavePhase,← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single (i,true)]
    · simp [before_self,hp]
    · intro j _ hj
      have hj' := (siteOrder X).injective.ne hj
      have hh : siteOrder X j < siteOrder X (i,false) ↔ siteOrder X j < siteOrder X (i,true) := by
        have he : siteOrder X (i,false) = siteOrder X (i,true)+1 := by simp [siteOrder_at]
        rw [he]
        omega
      cases σ j <;> simp [before,hh]
      split <;> simp
    simp
  rw [hp,neg_one_smul]
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [Matrix.neg_mulVec,Pi.neg_apply,← Matrix.mulVec_mulVec,D,D,Matrix.diagonal_mul_diagonal,
    Matrix.mulVec_diagonal,he,← Matrix.mulVec_mulVec,ladder_apply]
  cases σ (i,true) <;> simp

theorem lift_site (G : Lattice X) (i : X) :
    liftPlus G (siteOrder X) i =
      ladder (i,true) true * (ladder (i,false) false + (G.sign i:ℂ) • ladder (i,false) true) := by
  rw [liftPlus,Delta,Matrix.conjTranspose_mul,destroy_adj,destroy_adj,plus,bilinear]
  simp only [create,destroy,adjacent_pair,mul_add,Matrix.mul_smul]

end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

namespace Control
variable {M : Type} [Fintype M]

def flag (x : M) := hop x x
def switch (x : M) (B : Op M) := (1-flag x) + flag x * B

theorem pj_adj (x : M) : (flag x)ᴴ = flag x := by
  simp [flag,hop,Matrix.conjTranspose_mul,ladder_adj]

theorem pj_mul (x : M) : flag x * ladder x true = ladder x true := by
  have hh : ladder x false * ladder x true = 1 - hop x x := eq_sub_of_add_eq (anti_commute x)
  rw [flag,hop,mul_assoc,hh,hop,mul_sub,← mul_assoc,ladder_nilpotent,zero_mul,sub_zero,mul_one]

theorem mul_pj (x : M) : ladder x true * flag x = 0 := by
  rw [flag,hop,← mul_assoc,ladder_nilpotent,zero_mul]

theorem pj_sq (x : M) : flag x * flag x = flag x := by
  change flag x * (ladder x true * ladder x false) = _
  rw [← mul_assoc,pj_mul]
  rfl

theorem switch_gate (x : M) {B : Op M} (hb : IsGate B) (hc : Commute (flag x) B) :
    IsGate (switch x B) := by
  rw [IsGate,switch,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,Matrix.conjTranspose_mul,pj_adj]
  have he : (1-flag x) * flag x = 0 := by rw [sub_mul,one_mul,pj_sq,sub_self]
  have hf : flag x * (1-flag x) = 0 := by rw [mul_sub,mul_one,pj_sq,sub_self]
  rw [add_mul,mul_add,mul_add,mul_sub,mul_one,he,sub_zero,← mul_assoc,he,zero_mul,add_zero,
    mul_assoc _ (flag x) _,hf,mul_zero,zero_add,mul_assoc Bᴴ,← mul_assoc (flag x),pj_sq,
    hc.eq,← mul_assoc,show Bᴴ * B = 1 from hb,one_mul,sub_add_cancel]

theorem action (x : M) {B : Op M} (hc : Commute (ladder x true) Bᴴ) :
    act (switch x B) (ladder x true) = ladder x true * Bᴴ := by
  rw [act,switch,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul,pj_adj,mul_assoc,mul_add,mul_sub,mul_one,mul_pj,sub_zero,
    ← mul_assoc (ladder _ _),mul_pj,zero_mul,add_zero,add_mul,sub_mul,one_mul,pj_mul,
    sub_self,zero_add,mul_assoc,pj_mul,hc.eq]

def toggle (y : M) (z : ℝ) := ladder y true + (z:ℂ) • ladder y false

theorem toggle_adj (y : M) (z : ℝ) :
    (toggle y z)ᴴ = ladder y false + (z:ℂ) • ladder y true := by
  simp [toggle,Matrix.conjTranspose_smul,ladder_adj]

theorem toggle_gate (y : M) {z : ℝ} (hz : z*z = 1) : IsGate (toggle y z) := by
  rw [IsGate,toggle_adj,toggle]
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← Complex.ofReal_mul,hz,Complex.ofReal_one,one_smul,ladder_nilpotent,smul_zero,add_zero,zero_add]
  exact anti_commute y

theorem other {x y : M} (h : x ≠ y) (b : Bool) (z : ℝ) : Commute (ladder x b) (toggle y z) :=
  (show Commute _ _ from ladder_commute h b true).add_right
    ((show Commute _ _ from ladder_commute h b false).smul_right _)

theorem other_adj {x y : M} (h : x ≠ y) (b : Bool) (z : ℝ) : Commute (ladder x b) (toggle y z)ᴴ := by
  rw [toggle_adj]
  exact (show Commute _ _ from ladder_commute h b false).add_right
    ((show Commute _ _ from ladder_commute h b true).smul_right _)

end Control
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

namespace Control

def localGate (G : Lattice X) (i : X) : Operator X :=
  switch (i,true) (toggle (i,false) (G.sign i))

theorem local_unit (G : Lattice X) (i : X) : IsGate (localGate G i) :=
  switch_gate _ (toggle_gate _ (G.unit i))
    ((other (by simp : (i,true) ≠ (i,false)) true _).mul_left (other (by simp) false _))

theorem local_action (G : Lattice X) (i : X) : act (localGate G i) (ladder (i,true) true) =
    liftPlus G (siteOrder X) i := by
  rw [localGate,action _ (other_adj (by simp) _ _),toggle_adj,lift_site]

theorem foreign (G : Lattice X) {i j : X} (h : i ≠ j) (s b : Bool) :
    Commute (ladder (i,s) b) (localGate G j) := by
  have ht (a) : Commute (ladder (i,s) b) (ladder (j,true) a) := ladder_commute (by simp [h]) _ _
  have hf : Commute (ladder (i,s) b) (flag (j,true)) := (ht true).mul_right (ht false)
  exact ((Commute.one_right _).sub_right hf).add_right
    (hf.mul_right (other (by simp [h]) _ _))

theorem assembled (G : Lattice X) :
    ∃ V : Operator X, IsGate V ∧ ∀ i : X, act V (ladder (i,true) true) = liftPlus G (siteOrder X) i := by
  obtain ⟨V,hv,ha⟩ := pack_gates (localGate G) (local_unit G) Finset.univ
  refine ⟨V,hv,fun i => ?_⟩
  rw [ha i _ ?_,ite_eq_left (Finset.mem_univ _),local_action]
  intro j hj
  have hf := foreign G (Ne.symm hj)
  rw [local_action,lift_site]
  exact ⟨hf _ _,(hf _ _).mul_left ((hf _ _).add_left ((hf _ _).smul_left _))⟩

end Control

end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

theorem Moved.lift {o p : Ordering X} {U : Operator X} (h : Moved o p (Equiv.refl _) U)
    (G : Lattice X) (i : X) :
    act U (liftPlus G o i) = liftPlus G p i := by
  have hl (i : X) (s b) : act U (c o (i,s) b) = c p (i,s) b := h.letter i s b
  simp only [liftPlus,act_add,act_smul,act_adj,plus,bilinear,create,destroy,Delta,h.gate.act_mul,hl]

theorem lift_occ (G : Lattice X) (o : Ordering X) (i : X) :
    liftPlus G o i * (liftPlus G o i)ᴴ = n o i true := by
  have hh : liftPlus G (siteOrder X) i * (liftPlus G (siteOrder X) i)ᴴ = n (siteOrder X) i true := by
    have h := Control.toggle_gate (i,false) (G.unit i)
    rw [lift_site,← Control.toggle_adj,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      ladder_adj,mul_assoc,← mul_assoc _ (Control.toggle _ _),show _ = (1:Operator X) from h,
      one_mul,n_eq]
    rfl
  obtain ⟨U,hU⟩ := moved (siteOrder X) o (Equiv.refl X)
  have ha := congrArg (act U) hh
  rw [hU.gate.act_mul,act_adj,hU.lift] at ha
  exact ha.trans (hU.num i true)

def up (X : Type) : X ↪ Mode X := ⟨fun i => (i,true),fun _ _ h => congrArg Prod.fst h⟩

structure Decode (G : Lattice X) (o : Ordering X) (V : Operator X) : Prop where
  unit : IsGate V
  letters : ∀ i b, act V (ladder (up X i) b) = liftLetter G o i b

theorem decode (G : Lattice X) (o : Ordering X) : ∃ V, Decode G o V := by
  obtain ⟨V,hV,h⟩ := Control.assembled G
  obtain ⟨U,hU⟩ := moved (siteOrder X) o (Equiv.refl X)
  refine ⟨V*U,hV.mul hU.gate,?_⟩
  intro i b
  have ht : act (V*U) (ladder (up X i) true) = liftPlus G o i :=
    (act_chain V U _).trans ((congrArg (act U) (h i)).trans (hU.lift G i))
  cases b
  · change act _ (ladder _ (!true)) = (liftPlus G o i)ᴴ
    rw [← ladder_adj,act_adj,ht]
  exact ht

variable {G : Lattice X} {o : Ordering X} {V : Operator X}

theorem Decode.count (h : Decode G o V) (i : X) :
    act V (hop (up X i) (up X i)) = n o i true := by
  simp only [hop,h.unit.act_mul,h.letters,liftLetter,ite_true,Bool.false_eq_true,ite_false,lift_occ]

end Hubbard.Electron
