module

public import Hubbard.Ticket

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {D : Type} {f g : ℂ → D → ℂ}

/-- Uniformly finite sums of nonnegative powers of the common deformation
parameter. No regularity of the coefficients in the second argument is needed. -/
def PositivePowers (f : ℂ → D → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (c : J → D → ℂ),
    f = fun z t => ∑ j, c j t * z ^ n j

namespace PositivePowers

theorem const (v : D → ℂ) : PositivePowers (fun _ => v) :=
  ⟨Unit,inferInstance,fun _ => 0,fun _ => v,by simp⟩

theorem param : PositivePowers (fun z (_ : D) => z) :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ _ => 1,by simp⟩

theorem add (hf : PositivePowers f) (hg : PositivePowers g) :
    PositivePowers (fun z t => f z t + g z t) := by
  obtain ⟨J,F,n,c,rfl⟩ := hf
  obtain ⟨K,H,m,d,rfl⟩ := hg
  exact ⟨J ⊕ K,inferInstance,Sum.elim n m,Sum.elim c d,
    by simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]⟩

theorem mul (hf : PositivePowers f) (hg : PositivePowers g) :
    PositivePowers (fun z t => f z t * g z t) := by
  obtain ⟨J,F,n,c,rfl⟩ := hf
  obtain ⟨K,H,m,d,rfl⟩ := hg
  refine ⟨J × K,inferInstance,fun i => n i.1+m i.2,fun i t => c i.1 t*d i.2 t,?_⟩
  funext z t
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [pow_add]
  ring

theorem sub (hf : PositivePowers f) (hg : PositivePowers g) :
    PositivePowers (fun z t => f z t - g z t) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using hf.add ((const (fun _ => -1)).mul hg)

theorem pow (hf : PositivePowers f) (n : ℕ) :
    PositivePowers (fun z t => f z t ^ n) := by
  induction n with
  | zero => simpa using const (fun _ => 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {J : Type} (s : Finset J) {f : J → ℂ → D → ℂ}
    (hf : ∀ i ∈ s, PositivePowers (f i)) :
    PositivePowers (fun z t => ∑ i ∈ s, f i z t) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (fun _ => 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem prod {J : Type} (s : Finset J) {f : J → ℂ → D → ℂ}
    (hf : ∀ i ∈ s, PositivePowers (f i)) :
    PositivePowers (fun z t => ∏ i ∈ s, f i z t) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (fun _ => 1)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (hf i (mem_insert_self _ _)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))

end PositivePowers

def turn (θ : ℝ) : ℂ := wave 2 θ

theorem turn_pow (θ : ℝ) (n : ℕ) : turn θ ^ n = wave (↑(2*n : ℕ)) θ := by
  unfold turn wave
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

theorem turn_sum (h : 2*n < N) :
    (∑ i ∈ range N, turn (node N i)^n) = (0:ℂ)^n * N := by
  simp only [turn_pow]
  rw [wave_sum (by simpa)]
  by_cases hn : n = 0
  · simp [hn]
  simp [hn]

/-- The same discrete angular average works simultaneously at all records. -/
theorem PositivePowers.mean (hf : PositivePowers f) :
    ∀ᶠ N : ℕ in atTop, ∀ t,
      (∑ i ∈ range N, f (turn (node N i)) t) / N = f 0 t := by
  obtain ⟨J,F,d,c,rfl⟩ := hf
  filter_upwards [eventually_gt_atTop (univ.sup (fun j => 2*d j))] with N hN t
  have hn : 0 < N := Nat.zero_le _ |>.trans_lt hN
  have h0 : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_eq_iff h0,sum_comm,sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum,turn_sum ((le_sup (f:=fun j => 2*d j) hj).trans_lt hN),mul_assoc]

end Hubbard.Trig
