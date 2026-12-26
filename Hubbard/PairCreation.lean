module

public import Hubbard.Defects

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

theorem good_action (i : X) (ψ : Ket X) (σ : Config (Mode X)) :
    (good i *ᵥ ψ) σ = (1 - (defect σ i:ℂ)) * ψ σ := by
  rw [good,Matrix.sub_mulVec,Matrix.one_mulVec,Pi.sub_apply,bad_action,sub_mul,one_mul]

theorem bad_adj (i : X) : (bad i)ᴴ = bad i := by
  simp [bad,read]

theorem good_adj (i : X) : (good i)ᴴ = good i := by simp [good,bad_adj]

theorem bad_sq (i : X) : bad i * bad i = bad i := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [← Matrix.mulVec_mulVec,bad_action,bad_action]
  unfold defect
  split <;> simp

theorem good_sq (i : X) : good i * good i = good i := by
  simp [good,sub_mul,mul_sub,bad_sq]

theorem bad_good (i : X) : bad i * good i = 0 := by simp [good,mul_sub,bad_sq]
theorem good_bad (i : X) : good i * bad i = 0 := by simp [good,sub_mul,bad_sq]

theorem bad_comm (i j : X) : Commute (bad i) (bad j) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  simp only [← Matrix.mulVec_mulVec,bad_action]
  ring

theorem good_comm (i j : X) : Commute (good i) (good j) :=
  (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (bad_comm i j))

variable (o : Ordering X)

theorem bad_flip (i : X) (s b : Bool) :
    bad i * c o (i,s) b = c o (i,s) b * good i := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,bad_action,c_action,c_action,good_action]
  split
  · rename_i e
    subst b
    cases s <;> cases a : σ (i,true) <;> cases d : σ (i,false) <;> simp [defect,a,d]
  simp

theorem bad_away {k i : X} (h : k ≠ i) (s b : Bool) :
    Commute (bad k) (c o (i,s) b) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,bad_action,c_action,c_action,bad_action]
  split <;> simp [defect,h]
  ring

end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

variable (o : Ordering X)

theorem good_flip (i : X) (s b : Bool) :
    good i * c o (i,s) b = c o (i,s) b * bad i := by
  rw [good,sub_mul,bad_flip,one_mul,good,mul_sub,mul_one,sub_sub_cancel]

theorem good_away {k i : X} (h : k ≠ i) (s b : Bool) :
    Commute (good k) (c o (i,s) b) :=
  (Commute.one_left _).sub_left (bad_away o h s b)

theorem bad_bil_l {i j : X} (h : i ≠ j) (s t : Bool) :
    bad i * bilinear o i s j t = bilinear o i s j t * good i := by
  rw [bilinear,create,destroy,← mul_assoc,bad_flip,mul_assoc,(good_away o h _ _).eq,mul_assoc]

theorem bad_bil_r {i j : X} (h : i ≠ j) (s t : Bool) :
    bad i * bilinear o j t i s = bilinear o j t i s * good i := by
  rw [bilinear,create,destroy,← mul_assoc,(bad_away o h _ _).eq,mul_assoc,bad_flip,mul_assoc]

theorem bad_bil_away {i j k : X} (h : k ≠ i) (l : k ≠ j) (s t : Bool) :
    Commute (bad k) (bilinear o i s j t) :=
  (bad_away o h s true).mul_right (bad_away o l t false)

theorem bad_n (k i : X) (s : Bool) : Commute (bad k) (n o i s) := by
  by_cases h : k = i
  · subst k
    show bad i * n o i s = n o i s * bad i
    rw [n,bilinear,create,destroy,← mul_assoc,bad_flip,mul_assoc,good_flip,mul_assoc]
  exact bad_bil_away o h h s s

theorem bad_N (k : X) (s : Bool) : Commute (bad k) (N o s) :=
  Commute.sum_right _ _ _ fun i _ => bad_n o k i s

end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

def active (i j : X) : Operator X := good i * good j
def transfer (i j : X) : Operator X := ∑ s, link o i j s
def make (i j : X) := transfer o i j * active i j
def excite (i j : X) := make o i j + (make o i j)ᴴ
def gen (i j : X) := make o i j - (make o i j)ᴴ
def rest (i j : X) := transfer o i j - excite o i j

theorem active_swap (i j : X) : active i j = active j i := good_comm _ _
theorem transfer_swap (i j : X) : transfer o i j = transfer o j i :=
  Finset.sum_congr rfl fun _ _ => add_comm _ _
theorem make_swap (i j : X) : make o i j = make o j i := by
  rw [make,make,transfer_swap,active_swap]

theorem active_adj (i j : X) : (active i j)ᴴ = active i j := by
  rw [active,Matrix.conjTranspose_mul,good_adj,good_adj,(good_comm j i).eq]

theorem transfer_adj (i j : X) : (transfer o i j)ᴴ = transfer o i j := by
  simp only [transfer,Matrix.conjTranspose_sum,link_adj]

theorem make_adj (i j : X) : (make o i j)ᴴ = active i j * transfer o i j := by
  rw [make,Matrix.conjTranspose_mul,active_adj,transfer_adj]

theorem gen_adj (i j : X) : (gen o i j)ᴴ = -gen o i j := by
  simp [gen]

theorem active_sq (i j : X) : active i j * active i j = active i j := by
  rw [active,← mul_assoc,mul_assoc _ (good j),(good_comm j i).eq,← mul_assoc,
    good_sq,mul_assoc,good_sq]

theorem active_l (i j : X) : good i * active i j = active i j := by
  rw [active,← mul_assoc,good_sq]

theorem active_r (i j : X) : active i j * good i = active i j := by
  rw [active,mul_assoc,(good_comm j i).eq,← mul_assoc,good_sq]

theorem zero_l (i j : X) : bad i * active i j = 0 := by
  rw [active,← mul_assoc,bad_good,zero_mul]

theorem zero_r (i j : X) : active i j * bad i = 0 := by
  rw [active_swap,active,mul_assoc,good_bad,mul_zero]

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

variable {i j k : X}

theorem flip (h : i ≠ j) : bad i * transfer o i j = transfer o i j * good i := by
  simp only [transfer,Finset.mul_sum,Finset.sum_mul,link,mul_add,add_mul,
    bad_bil_l o h,bad_bil_r o h]

theorem born_pair (h : i ≠ j) : bad i * make o i j = make o i j := by
  rw [make,← mul_assoc,flip o h,mul_assoc,active_l]

theorem empty_pair (i j : X) : make o i j * bad i = 0 := by
  rw [make,mul_assoc,zero_r,mul_zero]

theorem kill (h : i ≠ j) : good i * make o i j = 0 := by
  rw [good,sub_mul,born_pair o h,one_mul,sub_self]

theorem active_make (h : i ≠ j) : active i j * make o i j = 0 := by
  rw [active_swap,active,mul_assoc,kill o h,mul_zero]

theorem make_active (i j : X) : make o i j * active i j = make o i j := by
  rw [make,mul_assoc,active_sq]

theorem rest_eq (h : i ≠ j) :
    rest o i j = (1 - active i j) * transfer o i j * (1 - active i j) := by
  have he := active_make o h
  rw [make,← mul_assoc] at he
  rw [rest,excite,make_adj,make,sub_mul,one_mul,mul_sub,mul_one,sub_mul,he]
  abel

theorem away (hi : k ≠ i) (hj : k ≠ j) : Commute (bad k) (transfer o i j) :=
  Commute.sum_right _ _ _ fun s _ => (bad_bil_away o hi hj s s).add_right
    (bad_bil_away o hj hi s s)

theorem comm_active (k i j : X) : Commute (bad k) (active i j) :=
  ((Commute.one_right _).sub_right (bad_comm k i)).mul_right
    ((Commute.one_right _).sub_right (bad_comm k j))

theorem make_away (hi : k ≠ i) (hj : k ≠ j) : Commute (bad k) (make o i j) :=
  (away o hi hj).mul_right (comm_active _ _ _)

theorem count_make (h : i ≠ j) (k : X) : bracket (bad k) (make o i j) =
    (if i = k then make o i j else 0) + (if j = k then make o i j else 0) := by
  by_cases hi : i = k
  · subst k
    simp [bracket,born_pair o h,empty_pair,h.symm]
  by_cases hj : j = k
  · subst k
    rw [make_swap]
    simp [bracket,born_pair o h.symm,empty_pair,h]
  simp [bracket,(make_away o (Ne.symm hi) (Ne.symm hj)).eq,hi,hj]

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

theorem N_transfer (i j : X) (s : Bool) : Commute (N o s) (transfer o i j) := by
  apply sub_eq_zero.mp
  change bracket _ _ = _
  simp only [transfer,link,bracket_sum,bracket_add,N_bracket,sub_self,add_zero,
    Finset.sum_const_zero]

theorem N_active (i j : X) (s : Bool) : Commute (N o s) (active i j) :=
  ((Commute.one_right _).sub_right (bad_N o i s).symm).mul_right
    ((Commute.one_right _).sub_right (bad_N o j s).symm)

theorem N_make (i j : X) (s : Bool) : Commute (N o s) (make o i j) :=
  (N_transfer o i j s).mul_right (N_active o i j s)

theorem N_gen (i j : X) (s : Bool) : Commute (N o s) (gen o i j) := by
  rw [gen,make_adj]
  exact (N_make o i j s).sub_right ((N_active o i j s).mul_right (N_transfer o i j s))

theorem D_make {i j : X} (h : i ≠ j) :
    bracket (doublons o) (make o i j) = make o i j := by
  have he : bracket (∑ k : X, bad k) (make o i j) = make o i j + make o i j := by
    simp only [sum_bracket,count_make o h,Finset.sum_add_distrib,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
  have hN := (N_make o i j true).add_left (N_make o i j false)
  rw [sum_bad o,bracket,add_mul,mul_add,sub_mul,mul_sub,hN.eq,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one] at he
  apply (smul_right_inj (by norm_num : (2:ℂ) ≠ 0)).mp
  rw [bracket,smul_sub,two_smul ℂ (make o i j),← he]
  abel

theorem D_adj : (doublons o)ᴴ = doublons o := by
  simp only [doublons,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,n_adj]
  exact Finset.sum_congr rfl fun _ _ => n_commute ..

theorem D_gen {i j : X} (h : i ≠ j) :
    bracket (doublons o) (gen o i j) = excite o i j := by
  have he := congrArg Matrix.conjTranspose (D_make o h)
  rw [bracket,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,D_adj] at he
  rw [gen,bracket_sub,D_make o h,excite,bracket,← neg_sub ((make o i j)ᴴ * doublons o) _,he,sub_neg_eq_add]

end Exchange
end Hubbard.Electron
