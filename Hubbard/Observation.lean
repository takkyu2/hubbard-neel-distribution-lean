module

public import Hubbard.Detect
public import Hubbard.Remove
public import Mathlib.Analysis.Complex.ExponentialBounds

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
open Circuit Flip
variable {m : ℕ} {I : Type} [Fintype I]

def visits (T : Finset X) (k : Signs X m) : Prop :=
  ∃ i ∈ T, ∃ a l, k l (i,a) ≠ 1

omit [Fintype X] in
theorem visits_neg {T : Finset X} {k : Signs X m} (h : ¬visits T k)
    (s : Signs X m) : Agree T (k*s) s := by
  intro i hi a l
  have he : k l (i,a) = 1 := by
    by_contra hn
    exact h ⟨_,hi,a,l,hn⟩
  simp only [Pi.mul_apply,he,one_mul]

def weightOn (a : I → ℝ) (k : I → Signs X m) (x : X) :=
  Flip.density a fun i => visits {x} (k i)

omit [Fintype X] in
theorem total_weight (a : I → ℝ) (k : I → Signs X m) (T : Finset X) :
    (Flip.density a fun i => visits T (k i)) ≤ ∑ x ∈ T, weightOn a k x := by
  have he (p : I → Prop) [DecidablePred p] : Flip.density a p =
      ∑ i, if p i then |a i| else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (p:=p) (Finset.univ.filter p) (by simp) (fun i => |a i|)).symm
  simp only [weightOn,he]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · rename_i h
    obtain ⟨x,hx,b,l,hn⟩ := h
    have hh : visits {x} (k i) := ⟨x,by simp,b,l,hn⟩
    exact le_trans (le_of_eq (ite_eq_left hh).symm)
      (Finset.single_le_sum (f:=fun y => if visits {y} (k i) then |a i| else 0)
        (by intros; split <;> positivity) hx)
  exact Finset.sum_nonneg fun _ _ => by split <;> positivity

omit [Fintype X] in
theorem union_bound {a : I → ℝ} {k : I → Signs X m} {r : ℝ}
    (h : ∀ x, weightOn a k x ≤ r) (T : Finset X) :
    (Flip.density a fun i => visits T (k i)) ≤ T.card*r :=
  (total_weight a k T).trans ((Finset.sum_le_sum (fun x _ => h x)).trans_eq (by simp))

theorem growth_rate {x a : ℝ} {n : ℕ} (hx : 0 ≤ x)
    (hr : x ≤ a*((n:ℝ)+1)) (ha : a ≤ 1) :
    Real.exp x-1 ≤ 3*a*8^n := by
  have he : Real.exp x-1 ≤ x*Real.exp x := by
    have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hp
    linarith
  have hg : x ≤ n+1 :=
    hr.trans (mul_le_of_le_one_left (by positivity) ha)
  have hh : Real.exp x ≤ 3^n*3 := by
    refine (Real.exp_le_exp.mpr hg).trans ?_
    rw [Real.exp_add,show (n:ℝ) = n*(1:ℝ) by ring,Real.exp_nat_mul]
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    gcongr
  have hv : (n:ℝ)+1 ≤ 2^n := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=n))
  have hp : 0 ≤ a := nonneg_of_mul_nonneg_left (hx.trans hr) (by positivity)
  apply he.trans
  calc
    _ ≤ (a*2^n)*(3^n*3) := mul_le_mul (hr.trans (mul_le_mul_of_nonneg_left hv hp)) hh
      (by positivity) (by positivity)
    _ = 3*a*(2*3)^n := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr; norm_num

variable {L : ℕ} {he : Even (L+3)} {Y : Finset (Site L)}
  {A : Family (m:=m) (Site L)} {q : ℝ}

def scale (Y : Finset X) (d r : ℝ) := 2*r*Real.exp d*(Y.card+1)

omit [Fintype X] in
theorem rate_local {a : I → ℝ} {k : I → Signs X m} {T Y : Finset X} {r d : ℝ}
    {n : ℕ} (ht : T.card ≤ Y.card+n)
    (hr : 0 ≤ r) (hw : ∀ x, weightOn a k x ≤ r) (hsc : scale Y d r ≤ 1) :
    Real.exp (2*((Flip.density a fun i => visits T (k i))*Real.exp d))-1 ≤
      3*scale Y d r*8^n := by
  apply growth_rate _ _ hsc
  · unfold Flip.density; positivity
  have hc : (T.card:ℝ) ≤ ((Y.card:ℝ)+1)*(n+1) := by
    exact_mod_cast ht.trans (show Y.card+n ≤ (Y.card+1)*(n+1) by nlinarith)
  unfold scale
  have hh := (union_bound hw T).trans (mul_le_mul_of_nonneg_right hc hr)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

variable {S : Type} [Fintype S] {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def changeRow (P : (S → B) →L[ℂ] (S → B)) (z : ℂ) (f : S → B) (s : S) :
    (S → B) →L[ℂ] B :=
  (ContinuousLinearMap.proj s).comp
    ((Motion.U P z).comp (Motion.R (Motion.U P (-z) f)) - Motion.R f)

omit [CompleteSpace B] in
theorem changeRow_apply (P : (S → B) →L[ℂ] (S → B)) (z : ℂ) (f : S → B)
    (s : S) (D : S → B) :
    changeRow P z f s D = Flip.op P D z f s - D s * f s := rfl

variable {a : I → ℝ} {k : I → Signs (Site L) m}
    {v : Signs (Site L) m → ℝ} {f : Family (m:=m) (Site L)} {K r d : ℝ} {z : ℂ}

theorem Tested.change (h : Tested he Y A q)
    (hr : 0 ≤ r) (hw : ∀ x, weightOn a k x ≤ r) (hsc : scale Y d r ≤ 1)
    (hv : ∀ i s, v (k i*s) ≤ v s+d)
    (hf : Fits v f K) (hk : 0 ≤ K) (hz : ‖z‖ ≤ 1) (s : Signs (Site L) m) :
    ‖Flip.op (source (Operator (Site L)) a k) A z f s - A s*f s‖ ≤
      K*Real.exp (v s)*(3*scale Y d r)*q := by
  refine h (changeRow (source (Operator (Site L)) a k) z f s) _ (by unfold scale; positivity) ?_
  intro n D hd
  obtain ⟨T,_,ht,_,hT,_⟩ := hd
  have hi (i) (hi : ¬visits T (k i)) (s) : D (k i*s) = D s :=
    hT _ _ (visits_neg hi s)
  have hh := local_conjugate a k (fun i => visits T (k i)) hi hv
    (norm_le_pi_norm D) (norm_nonneg _) hf hk hz s
  rw [changeRow_apply]
  refine hh.trans ?_
  have hu := rate_local ht hr hw hsc
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (show 0 ≤ K*‖D‖ by positivity)) (Real.exp_pos _).le).trans_eq
  ring

theorem Tested.row (h : Tested he Y A q)
    (hr : 0 ≤ r) (hw : ∀ x, weightOn a k x ≤ r) (hsc : scale Y d r ≤ 1)
    (hv : ∀ i s, v (k i*s) ≤ v s+d)
    (hf : Fits v f K) (hk : 0 ≤ K) (hz : ‖z‖ ≤ 1) (s : Signs (Site L) m) :
    ‖Flip.op (source (Operator (Site L)) a k) A z f s‖ ≤
      K*Real.exp (v s)*(‖A s‖+3*scale Y d r*q) := by
  have hh := h.change hr hw hsc hv hf hk hz s
  have hu := (norm_mul_le (A s) (f s)).trans (mul_le_mul_of_nonneg_left (hf s) (norm_nonneg _))
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hh hu).trans_eq (by ring))

end Cube
end Record
end Hubbard.Electron
