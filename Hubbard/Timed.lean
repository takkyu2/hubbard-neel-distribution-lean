module

public import Hubbard.Sandwich

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace
namespace Hubbard.Circuit
open Motion

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {Q K : ℝ}
    {𝒮 : Set (E →L[ℂ] E)} {φ : E →L[ℂ] F} {X : E}

abbrev Timed (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  List (ℂ × (E →L[ℂ] E))

def spanTime (W : Timed E) := (W.map fun p => ‖p.1‖).sum

def evalAt (W : Timed E) := (W.map fun p => U p.2 p.1).prod

omit [CompleteSpace E] in
theorem spanTime_nonneg (W : Timed E) : 0 ≤ spanTime W := by
  induction W with
  | nil => simp [spanTime]
  | cons a W ih => simpa only [spanTime,List.map_cons,List.sum_cons] using (add_nonneg (norm_nonneg a.1) ih)

theorem Growth.minus (h : Growth 𝒮 φ X Q K) {A : E →L[ℂ] E} (ha : A ∈ 𝒮)
    (hk : 0 ≤ K) {z : ℂ} (hz : ‖z‖*K < 1) :
    ‖φ (U A z X) - φ X‖ ≤ Q/(1-‖z‖*K)-Q := by
  have h1 := observe_series φ X 1 A z
  have h2 := (hasSum_geometric_of_lt_one (by positivity) hz).mul_left Q
  have h3 := (hasSum_nat_add_iff' 1).mpr h1
  have h4 := (hasSum_nat_add_iff' 1).mpr h2
  simp only [Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,inv_one,
    one_smul,one_apply_eq_self,mul_one,← div_eq_mul_inv] at h3 h4
  apply h3.norm_le_of_bounded h4
  intro n
  rw [norm_smul,norm_mul,norm_inv,Complex.norm_natCast,norm_pow]
  have hh := h (List.replicate (n+1) A) (fun _ he => (List.mem_replicate.mp he).2.symm ▸ ha)
  rw [List.prod_replicate,List.length_replicate] at hh
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  rw [mul_pow]
  have hn : 0 < ((n+1).factorial:ℝ) := by positivity
  field_simp


theorem Growth.timed (h : Growth 𝒮 φ X Q K) {W : Timed E}
    (hw : ∀ p ∈ W, p.2 ∈ 𝒮) (hk : 0 ≤ K) (hz : spanTime W*K < 1) :
    Growth 𝒮 φ (evalAt W X) (Q/(1-spanTime W*K)) (K/(1-spanTime W*K)) ∧
    ‖φ (evalAt W X)-φ X‖ ≤ Q/(1-spanTime W*K)-Q := by
  induction W with
  | nil => simpa [evalAt,spanTime] using h
  | cons p W ih =>
    rw [show spanTime (p::W) = spanTime W+‖p.1‖ by simp [spanTime,add_comm],add_mul] at hz ⊢
    have ha := hw p (List.mem_cons_self ..)
    have hv : spanTime W*K < 1 := by linarith [show 0 ≤ ‖p.1‖*K by positivity]
    have hd : 0 < 1-spanTime W*K := by linarith
    have he : ‖p.1‖*(K/(1-spanTime W*K)) < 1 := by
      rw [← mul_div_assoc,div_lt_one hd]
      linarith
    obtain ⟨hg,hh⟩ := ih (fun _ h => hw _ (List.mem_cons_of_mem _ h)) hv
    have hu := hg.update ha (by positivity) he
    have hm := hg.minus ha (by positivity) he
    have hr (c : ℝ) : c / (1-spanTime W*K) / (1-‖p.1‖*(K/(1-spanTime W*K))) =
        c/(1-(spanTime W*K+‖p.1‖*K)) := by
      have hj : 0 < 1-(spanTime W*K+‖p.1‖*K) := sub_pos.mpr hz
      have ht := sub_pos.mpr he
      field_simp
      ring
    rw [hr,hr] at hu
    rw [hr] at hm
    rw [show evalAt (p::W) X = U p.2 p.1 (evalAt W X) by
      simp only [evalAt,List.map_cons,List.prod_cons,mul_apply_eq_comp]]
    exact ⟨hu,(norm_sub_le_norm_sub_add_norm_sub _ (φ (evalAt W X)) _).trans
      ((add_le_add hm hh).trans_eq (by ring))⟩

theorem Growth.timed_bound (h : Growth 𝒮 φ X Q K) {W : Timed E}
    (hw : ∀ p ∈ W, p.2 ∈ 𝒮) (hk : 0 ≤ K) (hz : spanTime W*K ≤ 1/2) :
    ‖φ (evalAt W X)‖ ≤ 2*Q ∧ ‖φ (evalAt W X)-φ X‖ ≤ 2*Q*(spanTime W*K) := by
  have hq := (norm_nonneg _).trans h.apply
  have hd : 0 < 1-spanTime W*K := by linarith
  have ha : Q/(1-spanTime W*K) ≤ 2*Q := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left hz hq]
  obtain ⟨hg,hh⟩ := h.timed hw hk (lt_of_le_of_lt hz (by norm_num))
  refine ⟨hg.apply.trans ha,hh.trans ?_⟩
  rw [show Q/(1-spanTime W*K)-Q = Q/(1-spanTime W*K)*(spanTime W*K) by
    field_simp; ring]
  exact mul_le_mul_of_nonneg_right ha (mul_nonneg (spanTime_nonneg W) hk)

end Hubbard.Circuit

noncomputable section
open Classical Filter Topology NormedSpace
namespace Hubbard.Circuit
open Motion

variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

abbrev Steps (B : Type) := List (ℂ × B)

def clock (W : Steps B) : ℝ := (W.map fun p => ‖p.1‖).sum

def process (W : Steps B) := (W.map fun p => U p.2 p.1).prod

def rewind (W : Steps B) := (W.map fun p => U p.2 (-p.1)).reverse.prod

def actions (W : Steps B) : Timed B := W.map fun p => (p.1,Motion.adjoint p.2)

def push (W : Steps B) (X : B) := evalAt (actions W) X

omit [CompleteSpace B] [NormedRing B] [NormedAlgebra ℂ B] in
theorem clock_append (W V : Steps B) : clock (W++V) = clock W+clock V := by
  simp [clock]

omit [CompleteSpace B] in
theorem span_actions (W : Steps B) : spanTime (actions W) = clock W := by
  simp [clock,spanTime,actions,Function.comp_def]

omit [CompleteSpace B] in
theorem process_cons (z : ℂ) (A : B) (W : Steps B) :
    process ((z,A)::W) = U A z * process W := rfl

omit [CompleteSpace B] in
theorem rewind_cons (z : ℂ) (A : B) (W : Steps B) :
    rewind ((z,A)::W) = rewind W * U A (-z) := by
  simp [rewind]

omit [CompleteSpace B] in
theorem process_append (W V : Steps B) :
    process (W++V) = process W*process V := by simp [process]

omit [CompleteSpace B] in
theorem rewind_append (W V : Steps B) :
    rewind (W++V) = rewind V*rewind W := by simp [rewind]

theorem rewind_process (W : Steps B) : rewind W * process W = 1 := by
  induction W with
  | nil => simp [process,rewind]
  | cons p W ih =>
    rcases p with ⟨z,A⟩
    rw [rewind_cons,process_cons,mul_assoc,← mul_assoc (U A (-z)),U_cancel,one_mul,ih]

theorem process_rewind (W : Steps B) : process W * rewind W = 1 := by
  induction W with
  | nil => simp [process,rewind]
  | cons p W ih =>
    rcases p with ⟨z,A⟩
    rw [rewind_cons,process_cons,mul_assoc,← mul_assoc (process W),ih,one_mul,
      ← U_add,add_neg_cancel,U_zero]

theorem push_eq (W : Steps B) (X : B) :
    push W X = process W * X * rewind W := by
  induction W with
  | nil => simp [push,evalAt,actions,process,rewind]
  | cons p W ih =>
    rcases p with ⟨z,A⟩
    have he : push ((z,A)::W) X = U (pair A A) z (push W X) := rfl
    rw [he,pair_exp,ih,process_cons,rewind_cons]
    simp only [mul_assoc]

theorem push_mul (W : Steps B) (X Y : B) : push W (X*Y) = push W X * push W Y := by
  rw [push_eq,push_eq,push_eq]
  simp only [← mul_assoc]
  rw [mul_assoc (process W*X) (rewind W),rewind_process,mul_one]

theorem push_append (W V : Steps B) (X : B) : push (W++V) X = push W (push V X) := by
  rw [push_eq,push_eq,push_eq,process_append,rewind_append]
  simp only [mul_assoc]

end Hubbard.Circuit
