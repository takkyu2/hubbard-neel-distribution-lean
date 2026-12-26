module

public import Hubbard.CircuitEntry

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
namespace Branch
variable {I : Type} [Fintype I] {M : Submonoid (I → ℂ)} {a b : ℝ}
    {F G : I → Operator X}

open Charge Charge.Mask Signal
variable {Λ : Lattice X} {A B : Operator X} {i j : X} {Y : Finset X} {d : ℕ}
open Exchange
variable {o : Ordering X} {P : Operator X}

def invol (i : X) := bad i - good i

theorem invol_sq (i : X) : invol i * invol i = 1 := by
  rw [invol,sub_mul,mul_sub,mul_sub,bad_sq,good_sq,bad_good,good_bad,good]
  abel

theorem invol_adj (i : X) : (invol i)ᴴ = invol i := by
  rw [invol,Matrix.conjTranspose_sub,bad_adj,good_adj]

theorem invol_gate (i : X) : IsGate (invol i) := by rw [IsGate,invol_adj,invol_sq]

theorem invol_site (i : X) :
    invol i = atSite i (fun a b => bitSign a * bitSign b) := by
  rw [invol,bad_eq_mask,good_eq_mask]
  ext σ τ : 1
  by_cases h : σ = τ
  · subst τ
    cases h : σ (i,true) <;> cases g : σ (i,false) <;> norm_num [atSite,h,g,agree,bitSign]
  simp [atSite,h]

theorem invol_product (i : X) : Charge.Mask.Product Finset.univ (invol i) := by
  rw [invol_site]
  exact .site (Finset.mem_univ _) _ (.split bitSign bitSign bitSign_bound bitSign_bound)

theorem invol_comm (i j : X) : Commute (invol i) (invol j) := by
  rw [invol_site,invol_site]
  exact site_comm ..

theorem invol_odd (o : Ordering X) (i : X) (s b : Bool) :
    invol i * c o (i,s) b = -(c o (i,s) b * invol i) := by
  rw [invol,sub_mul,bad_flip,good_flip,mul_sub,neg_sub]

def Definite (P A : Operator X) := Commute P A ∨ P*A = -(A*P)

theorem invol_sign (h : Homogeneous A) (i : X) : Definite (invol i) A := by
  rcases h i with g|g
  · exact Or.inl (g.sub_left ((Commute.one_left _).sub_left g))
  right
  unfold Flips at g
  rw [invol,good,sub_mul,sub_mul,one_mul,mul_sub,mul_sub,mul_one,
    show bad i * A = A - A * bad i from eq_sub_of_add_eq g]
  abel

theorem Definite.prod {Q : Operator X} (h : Definite P A) (g : Definite Q A) :
    Definite (P*Q) A := by
  rcases h with h|h <;> rcases g with g|g
  · exact Or.inl (h.mul_left g)
  · right; rw [mul_assoc,g,mul_neg,← mul_assoc,h.eq,mul_assoc]
  · right; rw [mul_assoc,g.eq,← mul_assoc,h,neg_mul,mul_assoc]
  left
  rw [Commute,SemiconjBy,mul_assoc,g,mul_neg,← mul_assoc,h,neg_mul,neg_neg,mul_assoc]

def productSign (l : List X) := (l.map invol).prod

theorem product_gate (l : List X) : IsGate (productSign l) := by
  induction l with
  | nil => simp [productSign,IsGate]
  | cons i l ih => exact (invol_gate i).mul ih

theorem product_definite (h : Homogeneous A) (l : List X) : Definite (productSign l) A := by
  induction l with
  | nil => exact Or.inl (Commute.one_left _)
  | cons i l ih => exact (invol_sign h i).prod ih

theorem product_mask (l : List X) : Charge.Mask.Product Finset.univ (productSign l) := by
  induction l with
  | nil => exact .one _
  | cons i l ih => exact (invol_product i).mul ih

theorem product_past {l : List X} (h : ∀ j ∈ l, Commute (invol j) A) : Commute (productSign l) A := by
  induction l with
  | nil => exact Commute.one_left _
  | cons i l ih => exact (h i (by simp)).mul_left (ih fun j hj => h j (by simp [hj]))

theorem product_square (l : List X) : productSign l * productSign l = 1 := by
  induction l with
  | nil => simp [productSign]
  | cons i l ih =>
    have hh := product_past (l:=l) (A:=invol i) fun j _ => invol_comm j i
    change invol i * productSign l * (invol i * productSign l) = 1
    rw [← mul_assoc,mul_assoc _ _ (invol i),hh.eq,← mul_assoc,invol_sq,one_mul,ih]

theorem product_odd (o : Ordering X) (i : X) (s b : Bool)
    {l : List X} (h : l.Nodup) (hi : i ∈ l) :
    productSign l * c o (i,s) b = -(c o (i,s) b * productSign l) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    change invol j * productSign l * _ = -(_ * (invol j * productSign l))
    rw [List.nodup_cons] at h
    rcases List.mem_cons.mp hi with he|hi
    · subst j
      have hh := product_past (l:=l) (A:=c o (i,s) b) fun k hk =>
        (bad_away o (by grind : k ≠ i) s b).sub_left (good_away o (by grind) s b)
      rw [mul_assoc,hh.eq,← mul_assoc,invol_odd,neg_mul,mul_assoc]
    have hh : Commute (invol j) (c o (i,s) b) :=
      (bad_away o (by grind : j ≠ i) s b).sub_left (good_away o (by grind) s b)
    rw [mul_assoc,ih h.2 hi,mul_neg,← mul_assoc,hh.eq,mul_assoc]

def globalSign (X : Type) [Fintype X] : Operator X :=
  productSign (Finset.univ : Finset X).toList

theorem global_gate : IsGate (globalSign X) := product_gate _

theorem global_square : globalSign X * globalSign X = 1 := product_square _

theorem global_definite (h : Homogeneous A) : Definite (globalSign X) A := product_definite h _

theorem global_entry (Λ : Lattice X) : Entry Λ (globalSign X) 1 :=
  Entry.mask _ (product_mask _)

theorem global_odd (o : Ordering X) (i : X) (s b : Bool) :
    globalSign X * c o (i,s) b = -(c o (i,s) b * globalSign X) :=
  product_odd _ _ _ _ (Finset.nodup_toList _) (by simp)

theorem global_real : cc (globalSign X) = globalSign X := by
  have hh (i : X) : cc (invol i) = invol i := by
    simp only [invol,good,bad_eq (spinOrder X),n,map_sub,map_add,cc_smul,map_one,
      map_mul,cc_bilinear,map_ofNat]
  unfold globalSign productSign
  simp only [map_list_prod,List.map_map,Function.comp_def,hh]

end Branch
end Record
end Hubbard.Electron
