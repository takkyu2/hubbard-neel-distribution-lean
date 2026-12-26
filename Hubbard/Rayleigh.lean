module

public import Hubbard.Channels

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open scoped ComplexOrder
variable {A B C E F G H J : Channel M}

theorem safe_up (i : M) (h : 0 ≤ z.im) : safe o (up o i z) := by
  intro f hf X hx
  rw [LinearMap.comp_apply,up_apply]
  exact hf _ (hx.birth i h)

theorem safe_down (i : M) (h : z.im ≤ 0) : safe o (down o i z) := by
  intro f hf X hx
  rw [LinearMap.comp_apply,down_apply]
  exact hf _ (hx.death i (by simpa))

theorem good_up (i : M) {r : ℝ} (hr : 0 ≤ r) : Good o (up o i r) :=
  good_increment _ hr (safe_up _ _ le_rfl)

theorem good_down (i : M) {r : ℝ} (hr : 0 ≤ r) : Good o (down o i r) :=
  good_increment _ hr (safe_down _ _ le_rfl)

theorem good_charge (i : M) {r : ℝ} (hr : 0 ≤ r) : Good o (charge o i r) := by
  apply good_increment _ hr
  intro f hf X hx
  change f (charge o i r X) ≠ 0
  rw [charge_apply]
  exact regular_interact o hf i hr X hx

theorem good_hop (i j : M) {s : ℝ} (hs : 1+s ≠ 0) : Good o (hop o i j s) := by
  constructor
  · intro f hf X hx
    rw [LinearMap.comp_apply,hop_apply]
    exact hf _ (hx.move i j hs)
  · exact fun X hx => hx.mul_mul_conjTranspose_same _
  intro X _
  rw [hop_apply,move_head]

def blend {V : Type} [AddCommMonoid V] [Module ℂ V] (t : ℂ) (a b : V) :=
  (1-t) • a + t • b

theorem half_plane {a b : ℂ} (h : ∀ t : ℂ, 0 ≤ t.im → blend t a b ≠ 0) :
    a.re*b.im ≤ a.im*b.re := by
  by_contra! hneg
  have hn : b-a ≠ 0 := fun he => by rw [sub_eq_zero.mp he,mul_comm] at hneg; exact lt_irrefl _ hneg
  let t := -a/(b-a)
  have ht : 0 ≤ t.im := by
    unfold t
    rw [Complex.div_im]
    simp only [Complex.neg_im,Complex.neg_re,Complex.sub_re,Complex.sub_im,← sub_div]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    linarith
  apply h t ht
  have he : t*(b-a) = -a := div_mul_cancel₀ _ hn
  simp only [blend,smul_eq_mul]
  linear_combination he

theorem val_blend (w : ℂ) (A B : Channel M) (X : Op M) :
    val (blend w A B) X = blend w (val A X) (val B X) := by
  simp [val,blend]

theorem val_continuous (A : Channel M) : Continuous (fun t => val A (seed M t)) :=
  (A.continuous_of_finiteDimensional.comp seed_continuous).matrix_trace

variable {o}

theorem safe_side (h : ∀ w : ℂ, 0 ≤ w.im → safe o (blend w A B)) :
    (val A 1).re*(val B 1).im ≤ (val A 1).im*(val B 1).re := by
  have hh (t : ℝ) (ht : 0 < t) :
      (val A (seed M t)).re*(val B (seed M t)).im ≤
        (val A (seed M t)).im*(val B (seed M t)).re := by
    apply half_plane
    intro w hw
    rw [← val_blend]
    exact (h w hw).trace (upper_seed o ht)
  have ha := val_continuous A
  have hb := val_continuous B
  have hl := le_of_tendsto_of_tendsto
    (((Complex.continuous_re.comp ha).mul (Complex.continuous_im.comp hb)).continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto
    ((Complex.continuous_im.comp ha).mul (Complex.continuous_re.comp hb)).continuousWithinAt.tendsto
    (eventually_mem_nhdsWithin.mono (fun t ht => hh t ht))
  simpa using hl

theorem rayleigh (ha : Good o A) (hb : Good o B) (hc : Good o C) (he : Good o E)
    (h : ∀ t u : ℂ, 0 ≤ t.im → 0 ≤ u.im → safe o (blend t (blend u A B) (blend u C E))) :
    (val A 1).re*(val E 1).re ≤ (val B 1).re*(val C 1).re := by
  have hx := safe_side (o := o) (A := blend Complex.I A B) (B := blend Complex.I C E)
    (fun t ht => h t _ ht (by simp))
  rw [val_blend,val_blend,← ha.real,← hb.real,← hc.real,← he.real] at hx
  simp [blend] at hx
  linarith

theorem log_submodular (ha : Good o A) (hb : Good o B) (hc : Good o C) (he : Good o E)
    (h : ∀ t u : ℂ, 0 ≤ t.im → 0 ≤ u.im → safe o (blend t (blend u A B) (blend u C E))) :
    cost A + cost E ≤ cost B + cost C := by
  rw [cost,cost,cost,cost,← Real.log_mul ha.pos.ne' he.pos.ne',
    ← Real.log_mul hb.pos.ne' hc.pos.ne']
  exact Real.log_le_log (mul_pos ha.pos he.pos) (rayleigh ha hb hc he h)

end Transverse
end Hubbard
