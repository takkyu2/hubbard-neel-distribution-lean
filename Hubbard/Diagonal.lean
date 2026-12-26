module

public import Hubbard.Moderate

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
open Current

/-- Expansion in products of twice the physical longitudinal spin. -/
def Polynomial (o : Ordering X) (S : Set X) (P : Operator X) (m : ℕ) (c : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (l : I → List X) (a : I → ℂ),
    (∀ i, (l i).length ≤ m ∧ ∀ x ∈ l i, x ∈ S) ∧ ∑ i, ‖a i‖ ≤ c ∧
    (∑ i, a i • diagonalWord o (l i)) = P

namespace Polynomial
variable {o : Ordering X} {S : Set X} {P Q : Operator X} {m n : ℕ} {c d : ℝ}

theorem mono (h : Polynomial o S P m c) (hm : m ≤ n) (hc : c ≤ d) :
    Polynomial o S P n d := by
  obtain ⟨I,F,l,a,hl,ha,hp⟩ := h
  exact ⟨I,F,l,a,fun i => ⟨(hl i).1.trans hm,(hl i).2⟩,ha.trans hc,hp⟩

theorem nonneg (h : Polynomial o S P m c) : 0 ≤ c := by
  obtain ⟨I,F,l,a,hl,ha,hp⟩ := h
  exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans ha

theorem identity (o : Ordering X) (S : Set X) : Polynomial o S 1 0 1 := by
  refine ⟨Unit,inferInstance,fun _ => [],fun _ => 1,?_⟩
  simp [diagonal_nil]

theorem atom (o : Ordering X) {i : X} (hi : i ∈ S) :
    Polynomial o S (Current.Z o i) 1 1 := by
  refine ⟨Unit,inferInstance,fun _ => [i],fun _ => 1,?_⟩
  simp [diagonal_cons,diagonal_nil,hi]

theorem scale (h : Polynomial o S P m c) (a : ℂ) :
    Polynomial o S (a • P) m (‖a‖*c) := by
  obtain ⟨I,F,l,v,hl,hv,rfl⟩ := h
  refine ⟨I,F,l,fun i => a*v i,hl,?_,?_⟩
  · simp only [norm_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  simp only [Finset.smul_sum,smul_smul]

theorem add (h : Polynomial o S P m c) (g : Polynomial o S Q m d) :
    Polynomial o S (P+Q) m (c+d) := by
  obtain ⟨I,F,l,a,hl,ha,rfl⟩ := h
  obtain ⟨J,D,w,b,hw,hb,rfl⟩ := g
  refine ⟨I ⊕ J,inferInstance,Sum.elim l w,Sum.elim a b,?_,?_,?_⟩
  · exact fun i => Sum.rec hl hw i
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using add_le_add ha hb
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem mul (h : Polynomial o S P m c) (g : Polynomial o S Q n d) :
    Polynomial o S (P*Q) (m+n) (c*d) := by
  have hc := h.nonneg
  obtain ⟨I,F,l,a,hl,ha,rfl⟩ := h
  obtain ⟨J,D,w,b,hw,hb,rfl⟩ := g
  refine ⟨I × J,inferInstance,fun i => l i.1 ++ w i.2,fun i => a i.1*b i.2,?_,?_,?_⟩
  · rintro ⟨i,j⟩
    refine ⟨?_,fun x hx => ?_⟩
    · rw [List.length_append]; exact Nat.add_le_add (hl i).1 (hw j).1
    rcases List.mem_append.mp hx with hi|hj
    · exact (hl i).2 x hi
    exact (hw j).2 x hj
  · simp only [Fintype.sum_prod_type,norm_mul,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul ha hb (by positivity) hc
  rw [Finset.sum_mul]
  simp only [Fintype.sum_prod_type,diagonalWord,List.map_append,List.prod_append,
    Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (a i)]

theorem single_formula (o : Ordering X) (i : X) (s : Bool) :
    single o i s = (1/2:ℂ) • (Current.Z o i * Current.Z o i) +
      (if s then (1/2:ℂ) else -1/2) • Current.Z o i := by
  have h (s : Bool) : Electron.n o i s * Electron.n o i s = Electron.n o i s := by
    rw [n_eq]; exact Control.pj_sq _
  cases s <;> simp only [single,Bool.not_true,Bool.not_false,Current.Z,mul_sub,sub_mul,
    mul_one,h,n_commute o i i false true,ite_true,Bool.false_eq_true,ite_false] <;> module

theorem special (o : Ordering X) {i : X} (hi : i ∈ S) (s : Bool) :
    Polynomial o S (single o i s) 2 1 := by
  have hz := atom o hi
  rw [single_formula]
  have h := ((hz.mul hz).scale (1/2:ℂ)).add
    ((hz.mono (by decide : 1 ≤ 1+1) le_rfl).scale (if s then (1/2:ℂ) else -1/2))
  apply h.mono le_rfl
  cases s <;> norm_num [norm_div]

def ordinary (o : Ordering X) (i : X) (a c : ℝ) : Operator X :=
  (a:ℂ) • 1 + (Complex.I * (c:ℂ)) • sz o i

theorem ordinary_cost (o : Ordering X) {i : X} (hi : i ∈ S) (a c : ℝ) :
    Polynomial o S (ordinary o i a c) 1 (|a|+|c|/2) := by
  have h₀ := ((identity o S).mono (Nat.zero_le 1) le_rfl).scale (a:ℂ)
  have h₁ := (atom o hi).scale (Complex.I * (c:ℂ)/2)
  rw [Z_eq,smul_smul,div_mul_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)] at h₁
  have hf := h₀.add h₁
  simpa only [ordinary,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,one_mul,mul_one,Complex.norm_ofNat] using hf

def specialSite (o : Ordering X) (i : X) (a b c : ℂ) : Operator X :=
  a • 1 + b • single o i true + c • single o i false

theorem special_cost (o : Ordering X) {i : X} (hi : i ∈ S) (a b c : ℂ) :
    Polynomial o S (specialSite o i a b c) 2 (‖a‖+‖b‖+‖c‖) := by
  have h₀ := ((identity o S).mono (Nat.zero_le 2) le_rfl).scale a
  simpa only [specialSite,mul_one] using
    (h₀.add ((special o hi true).scale b)).add ((special o hi false).scale c)

end Polynomial
end Cube
end Record
end Hubbard.Electron
