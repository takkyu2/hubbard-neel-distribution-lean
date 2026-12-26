module

public import Hubbard.Clean
public import Hubbard.Levels

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace Set

namespace Hubbard.Flip
open Motion

variable {S B : Type} [Fintype S] [NormedRing B] [NormedAlgebra ℂ B]



open Circuit
variable {J : Type} {P : J → (S → B) →L[ℂ] (S → B)} {d : ℕ}
    {A D : S → B} {b c : ℝ}

/-- At grade n, dependence on at most n sources. At low grades the
separation of the labels excludes all dependence. -/
def Atom (P : J → (S → B) →L[ℂ] (S → B)) (d n : ℕ) (A : S → B) : Prop :=
  (∃ T : Finset J, T.card ≤ n ∧ ∀ i ∉ T, leaves (P i) A) ∧
  (n ≤ d → ∀ s t, A s = A t)

def Cost (P : J → (S → B) →L[ℂ] (S → B)) (d : ℕ) (A : S → B) (b : ℝ) : Prop :=
  ∀ (φ : (S → B) →L[ℂ] B) (k : ℝ), 0 ≤ k → Detection (Atom P d) φ k 8 →
    ‖φ A‖ ≤ k*b

omit [Fintype S] in
theorem Atom.mul {n m : ℕ} (h : Atom P d n A) (g : Atom P d m D) :
    Atom P d (n+m) (A*D) := by
  obtain ⟨⟨T,hT,h1⟩,h2⟩ := h
  obtain ⟨⟨Y,hY,g1⟩,g2⟩ := g
  refine ⟨⟨T ∪ Y,(Finset.card_union_le ..).trans (Nat.add_le_add hT hY),?_⟩,?_⟩
  · intro i hi f
    rw [mul_assoc,h1 i (fun h => hi (Finset.mem_union_left _ h)),
      g1 i (fun h => hi (Finset.mem_union_right _ h)),mul_assoc]
  intro hn s t
  rw [Pi.mul_apply,Pi.mul_apply,h2 (by omega) s t,g2 (by omega) s t]

theorem Atom.cost {n : ℕ} (h : Atom P d n A) : Cost P d A (8^n*‖A‖) := by
  intro φ k _ hk
  rw [← mul_assoc]
  exact hk n A h

theorem Cost.mono (h : Cost P d A b) (hc : b ≤ c) : Cost P d A c := by
  intro φ k hk hp
  exact (h φ k hk hp).trans (by gcongr)

theorem Cost.add (h : Cost P d A b) (g : Cost P d D c) : Cost P d (A+D) (b+c) := by
  intro φ k hk hp
  rw [map_add,mul_add]
  exact (norm_add_le ..).trans (add_le_add (h φ k hk hp) (g φ k hk hp))

theorem Cost.sub (h : Cost P d A b) (g : Cost P d D c) : Cost P d (A-D) (b+c) := by
  intro φ k hk hp
  rw [map_sub,mul_add]
  exact (norm_sub_le ..).trans (add_le_add (h φ k hk hp) (g φ k hk hp))

theorem Cost.smul (h : Cost P d A b) (z : ℂ) : Cost P d (z • A) (‖z‖*b) := by
  intro φ k hk hp
  rw [map_smul,norm_smul,mul_left_comm k]
  exact mul_le_mul_of_nonneg_left (h φ k hk hp) (norm_nonneg _)

theorem Cost.sum {I : Type} (T : Finset I) {f : I → S → B} {g : I → ℝ}
    (h : ∀ i ∈ T, Cost P d (f i) (g i)) : Cost P d (∑ i ∈ T, f i) (∑ i ∈ T, g i) := by
  intro φ k hk hp
  rw [map_sum,Finset.mul_sum]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => h i hi φ k hk hp)

theorem Cost.bound (h : Cost P d A b) (s : S) : ‖A s‖ ≤ b := by
  refine (h (ContinuousLinearMap.proj s) 1 zero_le_one ?_).trans_eq (one_mul _)
  intro n X _
  exact (norm_le_pi_norm X s).trans (le_mul_of_one_le_left (norm_nonneg _)
    (by rw [one_mul]; exact one_le_pow₀ (by norm_num)))

theorem Cost.tail (h : Cost P d A b) (s t : S) : ‖A s-A t‖ ≤ 2/8^d*b := by
  refine h ((ContinuousLinearMap.proj s : (S → B) →L[ℂ] B) - ContinuousLinearMap.proj t)
    _ (by positivity : 0 ≤ 2/(8:ℝ)^d) ?_
  intro n X hx
  change ‖X s-X t‖ ≤ _
  by_cases hn : n ≤ d
  · rw [hx.2 hn s t,sub_self,norm_zero]
    positivity
  have hp : (8:ℝ)^d ≤ 8^n := pow_le_pow_right₀ (by norm_num) (le_of_not_ge hn)
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_le_pi_norm X s) (norm_le_pi_norm X t)).trans
  rw [← two_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hp (by norm_num)


theorem Cost.mul (h : Cost P d A b) (g : Cost P d D c) (hb : 0 ≤ b) :
    Cost P d (A*D) (b*c) := by
  intro φ k hk hp
  rw [← mul_assoc]
  refine g (φ.comp (Motion.L A)) _ (by positivity) ?_
  intro m Y hY
  change ‖φ (A*Y)‖ ≤ _
  have ht : ‖φ (A*Y)‖ ≤ k*8^m*‖Y‖*b := by
    refine h (φ.comp (Motion.R Y)) _ (by positivity) ?_
    intro n X hX
    change ‖φ (X*Y)‖ ≤ _
    apply (hp (n+m) _ (hX.mul hY)).trans
    rw [pow_add]
    exact (mul_le_mul_of_nonneg_left (norm_mul_le X Y) (by positivity)).trans_eq (by ring)
  exact ht.trans_eq (by ring)

theorem Cost.const (ha : ∀ i, leaves (P i) A) (hc : ∀ s t, A s = A t) :
    Cost P d A ‖A‖ := by
  have ht : Atom P d 0 A := ⟨⟨∅,by simp,fun i _ => ha i⟩,fun _ => hc⟩
  simpa using ht.cost

theorem Cost.one [NormOneClass B] : Cost P d 1 1 := by
  apply (Cost.const (fun i f => by simp) (fun _ _ => rfl)).mono
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun s => by simp

theorem Cost.pow [NormOneClass B] (h : Cost P d A b) (hb : 0 ≤ b) (n : ℕ) :
    Cost P d (A^n) (b^n) := by
  induction n with
  | zero => simpa using (Cost.one (P:=P) (d:=d))
  | succ n ih => rw [pow_succ',pow_succ']; exact h.mul ih hb

theorem Cost.limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → S → B} {g : ι → ℝ}
    (h : ∀ᶠ i in l, Cost P d (f i) (g i)) (hf : Tendsto f l (𝓝 A))
    (hg : Tendsto g l (𝓝 b)) : Cost P d A b := by
  intro φ k hk hp
  exact le_of_tendsto_of_tendsto ((φ.continuous.tendsto A).comp hf).norm (hg.const_mul k)
    (h.mono fun _ ha => ha φ k hk hp)



variable [Fintype J]

theorem Cost.coarse (P : J → (S → B) →L[ℂ] (S → B)) (d : ℕ) (A : S → B) :
    Cost P d A (8^(Fintype.card J + d + 1)*‖A‖) := by
  apply Atom.cost
  exact ⟨⟨Finset.univ,by rw [Finset.card_univ]; omega,by simp⟩,fun h => by omega⟩

end Hubbard.Flip
