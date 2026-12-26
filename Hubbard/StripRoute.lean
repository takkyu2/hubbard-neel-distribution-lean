module

public import Hubbard.Panel

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {X D : Type} {f g : D → ℂ} {A B : ℝ}
variable {ι κ : Type} {S : Scope X D} {C : D → Prop}
  {i l : ι} {j k K : ℕ} {c ε ρ a u e : ℝ} {T : Finset ι}
variable [DecidableEq ι] [DecidableEq κ] {P : Panel ι D} {Q : Panel κ D} {b : κ}

def Link (S : Scope X D) (C : D → Prop) (P : Panel ι D) (i : ι)
    (Q : Panel κ D) (b : κ) : Prop :=
  Span S C (fun t => P.s t i * Q.x t b - Q.s t b * P.x t i) 1

theorem Panel.clear (hi : i ∈ P.L j) (t : D) :
    P.coeff j {i} t * (P.s t i / 64) = P.coeff j ∅ t := by
  have h := ticket_cancel hi (notMem_empty i) P.d P.r P.h (P.base t)
  rwa [show 1-P.base t i = P.s t i/64 by rw [Panel.base,raw];ring] at h

theorem Panel.Valid.difference (hp : P.Valid S C A) (hj : j < P.r)
    (hi : i ∈ P.L j) (hl : l ∈ P.L j) (h : Link S C P i P l) :
    Span S C (fun t => P.term j l t - P.term j i t) A := by
  by_cases he : i = l
  · simp only [he,sub_self]
    exact Span.zero.mono hp.nn
  have hc := hp.controls j hj {i,l} (by
    exact (card_insert_le i {l}).trans (by simp))
  have hh := (Span.weight h hc).scale (1/4096)
  have ht (t : D) : P.term j l t - P.term j i t =
      1/4096 * ((P.s t i * P.x t l - P.s t l * P.x t i) * P.coeff j {i,l} t) := by
    have hu := ticket_step hi hl he P.d P.r P.h (P.base t) (fun x => P.x t x/64)
    rw [show 1-P.base t i = P.s t i/64 by rw [base,raw];ring,
      show 1-P.base t l = P.s t l/64 by rw [base,raw];ring] at hu
    unfold term coeff
    rw [hu]
    ring
  simp_rw [ht]
  apply hh.mono
  rw [norm_div,norm_one,Complex.norm_ofNat,one_mul]
  exact mul_le_of_le_one_left hp.nn (by norm_num)

theorem Panel.Valid.bridge (hp : P.Valid S C A) (hq : Q.Valid S C B)
    (hj : j < P.r) (hk : k < Q.r) (hi : i ∈ P.L j) (hb : b ∈ Q.L k)
    (h : Link S C P i Q b) :
    Span S C (fun t =>
      P.coeff j ∅ t * Q.term k b t - P.term j i t * Q.coeff k ∅ t) (A*B) := by
  have hc := (hp.controls j hj {i} (by simp)).mul (hq.controls k hk {b} (by simp))
  have hh := (Span.weight h hc).scale (1/4096)
  have ht (t : D) : P.coeff j ∅ t * Q.term k b t - P.term j i t * Q.coeff k ∅ t =
      1/4096 * ((P.s t i * Q.x t b - Q.s t b * P.x t i) *
        (P.coeff j {i} t * Q.coeff k {b} t)) := by
    rw [← Panel.clear hi,← Panel.clear hb,term,term]
    ring
  simp_rw [ht]
  apply hh.mono
  rw [norm_div,norm_one,Complex.norm_ofNat,one_mul]
  exact mul_le_of_le_one_left (mul_nonneg hp.nn hq.nn) (by norm_num)

def Route (P : Panel ι D) (S : Scope X D) (C : D → Prop) (j : ℕ)
    (i l : ι) (d : ℕ) : Prop :=
  ∃ v : ℕ → ι, v 0 = i ∧ v d = l ∧ (∀ k ≤ d, v k ∈ P.L j) ∧
    ∀ k < d, Link S C P (v k) P (v (k+1))

theorem Panel.Valid.route (hp : P.Valid S C A) (hj : j < P.r)
    {d : ℕ} (hr : Route P S C j i l d) :
    Span S C (fun t => P.term j l t - P.term j i t) (d*A) := by
  obtain ⟨v,rfl,rfl,hm,he⟩ := hr
  have hh := Span.sum (range d)
    (f:=fun k t => P.term j (v (k+1)) t - P.term j (v k) t)
    (A:=fun _ => A) fun k hk => hp.difference hj (hm k (mem_range.mp hk).le)
      (hm (k+1) (mem_range.mp hk)) (he k (mem_range.mp hk))
  have ht (t : D) : (∑ k ∈ range d, (P.term j (v (k+1)) t - P.term j (v k) t)) =
      P.term j (v d) t - P.term j (v 0) t := sum_range_sub (fun k => P.term j (v k) t) d
  simpa only [ht,sum_const,card_range,nsmul_eq_mul] using hh

end Hubbard.Trig
