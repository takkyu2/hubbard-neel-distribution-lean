module

public import Hubbard.Model

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix

namespace Hubbard.Fermion

variable {M : Type} [Fintype M]

def bracket (A B : Op M) := A * B - B * A

theorem bracket_mul (A B C : Op M) :
    bracket A (B*C) = bracket A B * C + B * bracket A C := by
  unfold bracket
  noncomm_ring

theorem bracket_left (A B C : Op M) :
    bracket (A*B) C = A * bracket B C + bracket A C * B := by
  unfold bracket
  noncomm_ring

theorem bracket_sub (A B C : Op M) :
    bracket A (B-C) = bracket A B - bracket A C := by
  unfold bracket
  noncomm_ring

theorem bracket_add (A B C : Op M) :
    bracket A (B+C) = bracket A B + bracket A C := by
  unfold bracket
  noncomm_ring

theorem bracket_smul (A B : Op M) (z : ℂ) : bracket A (z • B) = z • bracket A B := by
  simp [bracket,smul_sub]

theorem bracket_sum {ι : Type} (A : Op M) (s : Finset ι) (B : ι → Op M) :
    bracket A (∑ i ∈ s, B i) = ∑ i ∈ s, bracket A (B i) := by
  simp [bracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

theorem sum_bracket {ι : Type} (s : Finset ι) (B : ι → Op M) (A : Op M) :
    bracket (∑ i ∈ s, B i) A = ∑ i ∈ s, bracket (B i) A := by
  simp [bracket,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

theorem bracket_E_c (o : Order M) (i j k : M) (s : Bool) :
    bracket (c o i true * c o j false) (c o k s) =
    (if j = k ∧ s = true then c o i true else 0) -
    (if i = k ∧ s = false then c o j false else 0) := by
  let A := c o i true
  let B := c o j false
  let C := c o k s
  have he : bracket (A*B) C = A * (B*C+C*B) - (A*C+C*A)*B := by
    unfold bracket
    noncomm_ring
  unfold A B C at he
  rw [he,car,car]
  cases s <;> simp [mul_ite,ite_mul]

theorem bracket_E_E (o : Order M) (i j k l : M) :
    bracket (c o i true * c o j false) (c o k true * c o l false) =
    (if j = k then c o i true * c o l false else 0) -
    (if i = l then c o k true * c o j false else 0) := by
  rw [bracket_mul,bracket_E_c,bracket_E_c]
  simp [ite_mul,mul_ite,sub_eq_add_neg]

end Hubbard.Fermion

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

variable (G : Lattice X) (o : Ordering X)

theorem create_adj (i : X) (s : Bool) : (create o i s)ᴴ = destroy o i s :=
  c_adj ..

theorem destroy_adj (i : X) (s : Bool) : (destroy o i s)ᴴ = create o i s :=
  c_adj ..

theorem bilinear_adj (i j : X) (a b : Bool) :
    (bilinear o i a j b)ᴴ = bilinear o j b i a := by
  rw [bilinear,bilinear,Matrix.conjTranspose_mul,create_adj,destroy_adj]

theorem n_eq (i : X) (s : Bool) : n o i s = hop (i,s) (i,s) := c_same ..

theorem n_adj (i : X) (s : Bool) : (n o i s)ᴴ = n o i s := bilinear_adj ..

theorem n_commute (i j : X) (s t : Bool) : n o i s * n o j t = n o j t * n o i s := by
  apply sub_eq_zero.mp
  change bracket _ _ = _
  simp only [n,bilinear,create,destroy,bracket_E_E]
  by_cases h : (i,s) = (j,t)
  · rw [h]; simp
  simp [h]

theorem link_adj (i j : X) (s : Bool) : (link o i j s)ᴴ = link o i j s := by
  simp [link,bilinear_adj,add_comm]

theorem hopping_adj : (hopping G o)ᴴ = hopping G o := by
  simp only [hopping,Matrix.conjTranspose_sum,link_adj]

theorem H_adj (t U : ℝ) : (H G o t U)ᴴ = H G o t U := by
  have hd : (doublons o)ᴴ = doublons o := by
    simp only [doublons,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,n_adj]
    exact Finset.sum_congr rfl fun _ _ => n_commute ..
  simp [H,hopping_adj,hd,Matrix.conjTranspose_smul]

theorem adj_plus (i : X) : (plus o i)ᴴ = minus o i := bilinear_adj ..
theorem adj_minus (i : X) : (minus o i)ᴴ = plus o i := bilinear_adj ..

theorem adj_TotalPlus : (TotalPlus o)ᴴ = TotalMinus o := by
  simp only [TotalPlus,TotalMinus,Matrix.conjTranspose_sum,adj_plus]

theorem adj_TotalMinus : (TotalMinus o)ᴴ = TotalPlus o := by
  simp only [TotalPlus,TotalMinus,Matrix.conjTranspose_sum,adj_minus]

theorem comm_plus (i j : X) (a b : Bool) :
    bracket (TotalPlus o) (bilinear o i a j b) =
      (if a then 0 else bilinear o i true j b) - (if b then bilinear o i a j false else 0) := by
  simp only [TotalPlus,plus,bilinear,create,destroy,sum_bracket,bracket_E_E,Prod.mk.injEq,
    Finset.sum_sub_distrib]
  cases a <;> cases b <;> simp

theorem comm_minus (i j : X) (a b : Bool) :
    bracket (TotalMinus o) (bilinear o i a j b) =
      (if a then bilinear o i false j b else 0) - (if b then 0 else bilinear o i a j true) := by
  simp only [TotalMinus,minus,bilinear,create,destroy,sum_bracket,bracket_E_E,Prod.mk.injEq,
    Finset.sum_sub_distrib]
  cases a <;> cases b <;> simp

end Hubbard.Electron
