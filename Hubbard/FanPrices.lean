module

public import Hubbard.DoubleEnds

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
open Mask
variable {o} {G : Lattice X} {d m n : ℕ}

variable {b b' c : ℝ}

open ChargeFlow Support
variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {Y Ω : Finset (Site L)} {V : Operator (Site L)} {p : Site L}
local notation "Λ" => squareBox he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {W : Operator (Site L) →L[ℝ] E} {T r e R J : ℝ} {q : ℕ}

variable {δ : ℝ}

variable {a : Bond L} {x₀ y₀ : Site L}



theorem Spend.sum {ι : Type} (s : Finset ι) {f : ι → Operator X}
    (h : ∀ i ∈ s, Spend o G S d (f i) b) :
    Spend o G S d (∑ i ∈ s, f i) ((s.card:ℝ) * b) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul];exact Spend.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_ * b) b]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem fan_touch (hp : p ∈ Ω) (ha : a ∈ fan p) : a ∈ touch he Ω := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  obtain ⟨⟨u,b⟩,_,rfl⟩ := Finset.mem_image.mp ha
  cases b <;> simp [tip,squareBox,hp]

theorem first_price (ha : a ∈ touch he (Halo.grow Y n)) :
    Spend ω Λ (Halo.grow Y (n+1)) 1 (firstEdge he ω a) 4 := by
  obtain ⟨hx,hy⟩ := endpoints (Finset.Subset.refl _) ha
  exact make_price hx hy (multiplicity_pos Λ a.1 a.2)

theorem outgoing_price (hp : p ∈ Halo.grow Y n) :
    Spend ω Λ (Halo.grow Y (n+1)) 1 (outgoing he ω p) 16 := by
  refine (Spend.sum (fan p) (f:=firstEdge he ω) fun _ ha =>
    first_price (fan_touch hp ha)).bound ?_
  have : ((fan p).card:ℝ) ≤ 4 := by exact_mod_cast fan_bound p
  linarith

theorem off_price (ha : a.1 ∈ Halo.grow Y n) :
    Spend ω Λ (Halo.grow Y (n+1)) 1 (offPair he ω a) 20 :=
  ((outgoing_price ha).sub (first_price (fan_touch ha (fan_start a)))).bound (by norm_num)



theorem burst_base (hJ : 1 ≤ J) (r : ℝ) (q : ℕ) :
    20 * |r| * J ≤ burst r J q := by
  have hJ₀ := zero_le_one.trans hJ
  rw [burst,price,abs_of_nonneg (show 0 ≤ 24*J by positivity)]
  linarith only [show 0 ≤ |r| * J by positivity,show 0 ≤ (q:ℝ) * |r| * J by positivity]

theorem burst_gain (hw : Window T r J δ q) (hR : 0 ≤ R) :
    |r| * (20 * (δ + burst r J q * (J * R))) ≤ δ + burst r J q ^ 2 * R := by
  have hb := burst_base hw.scale r q
  have hg := hw.burst_le
  have he : 20 * |r| ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) hw.scale).trans (hb.trans hg)
  linarith only [mul_le_mul_of_nonneg_right he hw.error,
    mul_le_mul_of_nonneg_right hb (mul_nonneg (burst_nonneg r J q) hR)]

theorem burst_tail (hw : Window T r J δ q) (hR : 0 ≤ R)
    (hT : Real.exp (-T) ≤ burst r J q) :
    Real.exp (-T) * (|r| * (16 * (J * R))) ≤ burst r J q ^ 2 * R := by
  have hJ := zero_le_one.trans hw.scale
  have hh : 16 * |r| * J ≤ burst r J q :=
    le_trans (by gcongr;norm_num) (burst_base hw.scale r q)
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul hT hh (by positivity) (burst_nonneg r J q)) hR]


end Charge
end Hubbard.Electron
