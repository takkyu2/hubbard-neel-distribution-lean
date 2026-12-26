module

public import Hubbard.ExcessTail

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset Real
open XY hiding single energy term
namespace Hubbard.Cascade
open Electron Electron.Readout Fermion Record Rotations
variable {x y z u a b c d k K C W N A : ℝ}
open Counts
variable {Ω ι : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure ν] {I : Finset ι} {E : ι → Set Ω} {P : Finset ι → Prop}
    {m n d₀ : ℕ}
variable {κ : Type} {J : Finset κ} {U : κ → Finset ι} {h : ℕ}


omit [MeasurableSpace Ω] in
theorem excess_nearby (hx : 0 ≤ x) (j : κ) :
    excess x a d₀ U E j ⊆ nearby U E j := by
  intro r hr
  by_contra h
  have hf : failed (U j) E r = ∅ := by
    ext i
    simp only [failed,mem_filter,notMem_empty,iff_false]
    exact fun ⟨hi,he⟩ => h (Set.mem_iUnion₂.mpr ⟨i,hi,he⟩)
  change 40*x*d₀ < a*Counts.count (U j) E r at hr
  simp only [Counts.count,hf,card_empty,Nat.cast_zero,mul_zero] at hr
  exact hr.not_ge (by positivity)

theorem excess_mean [IsProbabilityMeasure μ] {d₁ : ℕ}
    (hx : Huge x) (hk : 1 ≤ k) (hd : Bias.Dominated μ ν (tiltCap x k))
    (hy : 0 ≤ y) (hy' : y ≤ 94/100*x) (hb : 2*(b+1) ≤ powR y (8/10))
    (ht : Tail μ I E P (quotaN x k y) (powR y (8/10))) (hp : Packable I P d₀)
    (hi : Bulk x k I.card 3) (he : ∀ i ∈ I, MeasurableSet (E i))
    (hj : Bulk x k J.card 3) (hu : ∀ j ∈ J, U j ⊆ I)
    (hs : ∀ j ∈ J, ((U j).card:ℝ) ≤ exp b)
    (hr : ∀ i ∈ I, ((J.filter (fun j => i ∈ U j)).card:ℝ) ≤ powR x (1/10000))
    (hq : Packable J (fun A => (A : Set κ).PairwiseDisjoint U) d₁)
    (h₀ : (d₀:ℝ) ≤ powR x (1/10000)) (h₁ : (d₁:ℝ) ≤ powR x (1/10000)) :
    Bulk x k (∑ j ∈ J, ν.real (excess x (powR y (8/10)) d₀ U E j)) (8104/10000) := by
  have hx' : 1000000 ≤ x := hx
  have hk' := zero_le_one.trans hk
  have hm j (h : j ∈ J) := excess_meas x (powR y (8/10)) d₀ he (hu j h)
  rcases le_total (powR y (8/10)) (20*x) with ha|ha
  · have h := excess_tail (by linarith : 0 < x) hk hy (pos _ _) ha hb ht hp hu hs
    have h' := intermediate (y:=0) hx hk (by linarith)
      (by simp only [powR,mul_zero,exp_zero];linarith : powR 0 (8/10) ≤ 10*x)
      (by linarith) hj h hq hm hd le_rfl h₁
    rw [show powR 0 (81/100) = 1 by simp [powR],one_mul] at h'
    exact h'.relax hx.nn hk' (by norm_num)
  have h : ScaleTail μ I E x k y := ⟨hy',by linarith,hi,he,P,d₀,hp,h₀,ht⟩
  refine le_trans ?_ ((h.near hx hk hd hy hu hr).relax hx.nn hk' (by norm_num :
    (8103/10000:ℝ)+1/10000 ≤ 8104/10000))
  exact sum_le_sum fun j _ => measureReal_mono (excess_nearby hx.nn j)


end Hubbard.Cascade
