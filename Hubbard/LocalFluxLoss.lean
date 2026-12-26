module

public import Hubbard.FluxPrice
public import Hubbard.DeletionLoss

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R P E U V : Finset X} {f g a b w : X → ℝ}
  {A B C M δ ε : ℝ} {τ : X → X} {locked : Prop}
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal
variable {n L l j k d : ℕ} {z o : Site L} {s t : Signal.Index} {W : Finset (Site L)}
open Weave
variable {p : Plane} {r r' : Space (Site L)} {i : Site L}
variable {c σ : ℝ} {m N : ℕ} {R P E : Finset (Site L)} {α : Probe W n l}
  {x : ℝ} {he : Even (L+3)} {F : W → Space (Site L) → ℝ}
open Fermion
variable {ι : Type} [Fintype ι] {D : ι → Finset (Site L)}
    {score : ι → Space (Site L) → ℝ} {π : Config ι} {J : Finset ι}

def fullFee (W : Finset (Site L)) (l n : ℕ) (C : ℝ) :=
  (1/(l:ℝ))*(W.card*(2*C)) + W.card*major n

theorem fullFee_nonneg (hc : 0 ≤ C) : 0 ≤ fullFee W l n C :=
  add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)

theorem Probe.value_bound (α : Probe W n l) (p : Plane) (hc : 0 ≤ C) (r : Space (Site L)) :
    |α.value (chart p C r)| ≤ (1/(l:ℝ))*(W.card*(2*C)) := by
  have h := α.flow.weak (chart p C r α.left) (chart p C r α.right)
    (fun h => by rw [α.eq h])
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun j _ => by
    rw [two_mul]
    exact add_le_add (chart_bound p hc r _ j) (chart_bound p hc r _ j)

theorem total_error (α : Probe W n l) (hc : 0 ≤ C) (hr : R ⊆ W)
    (hf : Tested he n F α.edge p x c) (r : Space (Site L)) :
    |α.value (chart p C r) - ∑ z ∈ R, pad F r z| ≤ fullFee W l n C := by
  refine (abs_sub _ _).trans (add_le_add (α.value_bound p hc r) ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hu (z : Site L) (hz : z ∈ R) : |pad F r z| ≤ major n := by
    rw [pad,dite_eq_left (hr hz)]
    exact hf.supported.bounded _ _
  apply (sum_le_card_nsmul _ _ _ hu).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hr)) (Real.exp_pos _).le

def noticed (J : Finset ι) (score : ι → Space (Site L) → ℝ) (π : Config ι) (r : Space (Site L)) :=
  ∀ i ∈ J, 3/4 ≤ score i r → π i = true

def localFee (α : Probe W n l) (D : ι → Finset (Site L)) (C : ℝ) (J : Finset ι)
    (score : ι → Space (Site L) → ℝ) (π : Config ι) (r : Space (Site L)) (i : ι) :=
  if π i then cutPrice W (D i) (shift α.offset) (1/l) C (major n)
  else if 3/4 ≤ score i r then if i ∈ J then fullFee W l n C else 0 else 0

omit [Fintype ι] in
theorem localFee_nn (hc : 0 ≤ C) (i : ι) : 0 ≤ localFee α D C J score π r i := by
  unfold localFee
  split
  · exact cutPrice_nn (by positivity) hc (Real.exp_pos _).le
  split
  · split
    · exact fullFee_nonneg hc
    exact le_rfl
  exact le_rfl

theorem overlooked (hc : 0 ≤ C) (h : ¬noticed J score π r) (α : Probe W n l)
    (D : ι → Finset (Site L)) :
    fullFee W l n C ≤ ∑ i, localFee α D C J score π r i := by
  unfold noticed at h
  push Not at h
  obtain ⟨i,hi,ha,hb⟩ := h
  apply le_trans _ (single_le_sum (f:=localFee α D C J score π r)
    (fun j _ => localFee_nn hc j) (mem_univ i))
  simp [localFee,hb,ha,hi]

theorem localFee_pays (hc : 0 ≤ C) :
    cost W (survive R D univ π) P E (shift α.offset) (1/l) C (major n)
      (Real.exp (-(n:ℝ)^102)) ≤
    cost W R P E (shift α.offset) (1/l) C (major n) (Real.exp (-(n:ℝ)^102)) +
      ∑ i, localFee α D C J score π r i := by
  apply (charge_union (univ.filter fun i => π i) D (by positivity) hc (Real.exp_pos _).le
    (Real.exp_pos _).le).trans
  rw [sum_filter]
  apply add_le_add le_rfl
  refine sum_le_sum fun i _ => ?_
  split
  · next h => simp [localFee,h,major]
  exact localFee_nn hc _

theorem local_estimate (h : Levels n c C) (hm : UniformMesh c σ n m) (hL : Weave.side n ≤ L+3)
    (hf : Tested he n F α.edge p x c) (hs : R ⊆ W)
    (hr : noticed J score π r → Retained α p c r (survive R D univ π) P E) :
    |α.value (chart p C r) - ∑ z ∈ survive R D univ π, pad F r z| ≤
      cost W R P E (shift α.offset) (1/l) C (major n) (Real.exp (-(n:ℝ)^102)) +
        ∑ i, localFee α D C J score π r i := by
  by_cases hh : noticed J score π r
  · exact ((hr hh).restore h hm hL hf).trans (localFee_pays h.nonneg)
  exact (total_error α h.nonneg (sdiff_subset.trans hs) hf r).trans
    ((overlooked h.nonneg hh α D).trans (le_add_of_nonneg_left (charge_nn
      (by positivity) h.nonneg (Real.exp_pos _).le (Real.exp_pos _).le)))

end Hubbard.Flux
