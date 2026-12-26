module

public import Hubbard.ReferenceSpin

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Charge Electron.Exchange Transverse
namespace LocalTurn
variable {L : ℕ} (he : Even (L+3))
local notation "Γ" => squareBox he
local notation "Y" => Site L
local notation "ω" => spinOrder Y
variable {ψ : Ket (Site L)} {p r : ℝ} {C S : Finset (Bond L)}

variable {v a : Site L → ℝ} {m d : ℝ}

variable {I : Finset (Site L)}

variable {w b : Site L → ℝ} {N E : ℝ} {n : ℕ}

def outer (I : Finset Y) :=
  ((Support.touch he I).biUnion fun e => ({e.1,tip Γ e} : Finset Y)) \ I

theorem outer_size (I : Finset Y) : (outer he I).card ≤ I.card*8 := by
  refine (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (fun e (_ : e ∈ Support.touch he I) =>
    Finset.card_le_two (a:=e.1) (b:=tip Γ e))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (Nat.mul_le_mul_right 2 (Support.touch_le he I)).trans_eq (by ring)

theorem outer_rim (I : Finset Y) :
    Rim he (contact he Finset.univ I) I (fun i => i ∈ outer he I) := by
  intro e h
  have he' := (Finset.mem_inter.mp h).2
  exact ⟨fun hi => Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e,he',by simp⟩,hi⟩,
    fun hj => Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e,he',by simp⟩,hj⟩⟩

structure Shield (he : Even (L+3)) (I : Finset (Site L)) (b v w : Site L → ℝ)
    (m N E : ℝ) : Prop where
  side : 0 < N
  size : (I.card:ℝ) ≤ N
  bound : 0 ≤ m
  first : ∀ i, |v i| ≤ m
  second : ∀ i, |w i| ≤ m
  exterior : ∀ i, i ∉ I → v i = w i
  rim : ∀ i ∈ outer he I, v i = 0
  high : ∀ i, v i ≠ w i → b i = 1/2
  low : ∀ i ∈ outer he I, b i = -(1/2)
  smooth : Smooth (squareBox he) b
  energy : dirichlet (squareBox he) b ≤ E

def power (m N r : ℝ) := 2*(m+4096)*N^2*r^2

def fill (A : Finset Y) (m N r : ℝ) (i : Y) := if i ∈ A then power m N r else 0

def changes {M : Type} [Fintype M] (v w : M → ℝ) :=
  Finset.univ.filter fun i => v i ≠ w i

theorem power_pos (hm : 0 ≤ m) (hN : 0 < N) (hr : 0 < r) : 0 < power m N r := by
  unfold power
  positivity

theorem power_pay (m r : ℝ) (hN : 0 < N) :
    power m N r * (1/N)^2 = 2*(m+4096)*r^2 := by
  unfold power
  field_simp

theorem fill_nn (A : Finset Y) (hm : 0 ≤ m) (hN : 0 < N) (hr : 0 < r) (i : Y) :
    0 ≤ fill A m N r i := by
  unfold fill
  split
  · exact (power_pos hm hN hr).le
  exact le_rfl

theorem fill_sum (A : Finset Y) (m N r : ℝ) :
    (∑ i, fill A m N r i) = A.card * power m N r := by
  simp only [fill,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul]

variable {he}

theorem Shield.swap (h : Shield he I b v w m N E) : Shield he I b w v m N E := by
  refine ⟨h.side,h.size,h.bound,h.second,h.first,fun i hi => (h.exterior i hi).symm,
    ?_,fun i hi => h.high i (Ne.symm hi),h.low,h.smooth,h.energy⟩
  exact fun i hi => (h.exterior i (Finset.mem_sdiff.mp hi).2).symm.trans (h.rim i hi)

theorem Shield.card (h : Shield he I b v w m N E) :
    ((changes v w).card:ℝ) ≤ N := by
  have hh : changes v w ⊆ I := by
    intro i hi
    exact by_contra fun hn => (Finset.mem_filter.mp hi).2 (h.exterior i hn)
  exact (Nat.cast_le.mpr (Finset.card_le_card hh)).trans h.size

theorem scaled_le (r : ℝ) {i : Y} (hi : |v i| ≤ m) :
    |scaled r v i| ≤ m*r^2 := by
  rw [scaled,abs_mul,abs_of_nonneg (sq_nonneg r),mul_comm]
  exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)

theorem Shield.pins (h : Shield he I b v w m N E) (hr : 0 < r) :
    Pins r 1 (1/N) (scaled r v) (scaled r w) (fill (changes v w) m N r) := by
  intro i hi
  have hx : v i ≠ w i := fun he => hi (by simp [scaled,he])
  have hc : i ∈ changes v w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  rw [fill,ite_eq_left hc,power_pay m r h.side,div_one]
  exact ⟨power_pos h.bound h.side hr,by linarith only [scaled_le r (h.first i)]⟩

def allowance (m N : ℝ) := m + 2*(m+4096)*N^2

theorem Shield.guarded (h : Shield he I b v w m N E) (hr : 0 < r) :
    Guarded he Finset.univ I r (allowance m N) (1/N)
      (scaled r v) (fill (outer he I) m N r) := by
  have hN := h.side
  have hm := h.bound
  refine ⟨hr.le,by unfold allowance;positivity,by positivity,?_,
    fill_nn _ hm hN hr,?_,Rim.imp he (outer_rim he I) ?_⟩
  · intro i
    have hu : |fill (outer he I) m N r i| ≤ power m N r := by
      rw [abs_of_nonneg (fill_nn _ hm hN hr i),fill]
      split
      · exact le_rfl
      exact (power_pos hm hN hr).le
    exact (add_le_add (scaled_le r (h.first i)) hu).trans_eq (by unfold power allowance; ring)
  · intro i hi
    exact ite_eq_right fun h' => (Finset.mem_sdiff.mp h').2 hi
  intro i hi
  rw [fill,ite_eq_left hi,power_pay m r hN]
  exact ⟨by simp [scaled,h.rim i hi],power_pos hm hN hr,
    by linarith only [mul_nonneg hm (sq_nonneg r)]⟩

theorem Shield.l1 (h : Shield he I b v w m N E) (r : ℝ) :
    ∑ i, |scaled r v i - scaled r w i| ≤ N * (2*m*r^2) := by
  have hm := h.bound
  have ht := Finset.sum_le_card_nsmul (changes v w)
    (fun i => |scaled r v i - scaled r w i|) (2*m*r^2) (fun i _ =>
      (abs_sub _ _).trans (by linarith only [scaled_le r (h.first i),scaled_le r (h.second i)]))
  rw [nsmul_eq_mul] at ht
  rw [← Finset.sum_subset (Finset.subset_univ (changes v w)) (f:=fun i =>
    |scaled r v i - scaled r w i|) (by
      intro i _ hi
      simp [changes] at hi
      simp [scaled,hi])]
  exact ht.trans (mul_le_mul_of_nonneg_right h.card (by positivity))

theorem Shield.fills (h : Shield he I b v w m N E) (hr : 0 < r) :
    (∑ i, fill (changes v w) m N r i) + (∑ i, fill (outer he I) m N r i) ≤
      9*N * power m N r := by
  have ho : ((outer he I).card:ℝ) ≤ I.card * 8 := by exact_mod_cast outer_size he I
  rw [fill_sum,fill_sum,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [ho,h.card,h.size])
    (power_pos h.bound h.side hr).le

end LocalTurn
end Hubbard
