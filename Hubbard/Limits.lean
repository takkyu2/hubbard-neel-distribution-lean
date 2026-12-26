module

public import XXZ.Model
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard

/-- Mishra–Senthilkumar, Theorem 1.2 (joint-limit part), as an explicit premise.
The set is the one-component Bragg weights, not the radii. -/
def Comparison (A : Set ℝ) (q : ℕ → ℝ) : Prop :=
  3 * sInf A ≤ liminf q atTop ∧ limsup q atTop ≤ 3 * sSup A

theorem squeeze_comparison {A : Set ℝ} {R : ℝ} {q : ℕ → ℝ}
    (hs : A = {R^2 / 3}) (hb : ∀ᶠ n in atTop, q n ∈ Set.Icc (0:ℝ) 1)
    (h : Comparison A q) : Tendsto q atTop (𝓝 (R^2)) := by
  rw [Comparison, hs, csInf_singleton, csSup_singleton, show 3 * (R^2/3) = R^2 by ring] at h
  exact tendsto_of_le_liminf_of_limsup_le h.1 h.2
    (isBoundedUnder_of_eventually_le (hb.mono fun _ h' => h'.2))
    (isBoundedUnder_of_eventually_ge (hb.mono fun _ h' => h'.1))

/-- A joint limit gives both iterated upper and lower limits even if the inner
ordinary limits have not been shown to exist. -/
theorem iterated {X Y : Type} {l : Filter X} {m : Filter Y} [m.NeBot] {r : ℝ}
    {f : X → Y → ℝ} (h : Tendsto (Function.uncurry f) (l ×ˢ m) (𝓝 r)) :
    Tendsto (fun x => liminf (f x) m) l (𝓝 r) ∧
    Tendsto (fun x => limsup (f x) m) l (𝓝 r) := by
  have hbox {a b : ℝ} (ha : a < r) (hb : r < b) :
      ∀ᶠ x in l, a ≤ liminf (f x) m ∧ liminf (f x) m ≤ limsup (f x) m ∧
        limsup (f x) m ≤ b := by
    filter_upwards [(h.eventually (Ioo_mem_nhds ha hb)).curry] with x hx
    have h₁ : ∀ᶠ y in m, a ≤ f x y := hx.mono fun _ hy => hy.1.le
    have h₂ : ∀ᶠ y in m, f x y ≤ b := hx.mono fun _ hy => hy.2.le
    have h₃ := isBoundedUnder_of_eventually_le h₂
    have h₄ := isBoundedUnder_of_eventually_ge h₁
    exact ⟨le_liminf_of_le h₃.isCoboundedUnder_ge h₁, liminf_le_limsup h₃ h₄,
      limsup_le_of_le h₄.isCoboundedUnder_le h₂⟩
  constructor <;> apply tendsto_order.mpr <;> constructor
  · intro a ha
    obtain ⟨c,hac,hcr⟩ := exists_between ha
    exact (hbox hcr (lt_add_one r)).mono fun _ hx => hac.trans_le hx.1
  · intro b hb
    obtain ⟨c,hrc,hcb⟩ := exists_between hb
    exact (hbox (sub_one_lt r) hrc).mono fun _ hx => (hx.2.1.trans hx.2.2).trans_lt hcb
  · intro a ha
    obtain ⟨c,hac,hcr⟩ := exists_between ha
    exact (hbox hcr (lt_add_one r)).mono fun _ hx => hac.trans_le (hx.1.trans hx.2.1)
  · intro b hb
    obtain ⟨c,hrc,hcb⟩ := exists_between hb
    exact (hbox (sub_one_lt r) hrc).mono fun _ hx => hx.2.2.trans_lt hcb

theorem both_orders {X Y : Type} {l : Filter X} {m : Filter Y} [m.NeBot] [l.NeBot]
    {r : ℝ} {f : X → Y → ℝ} (h : Tendsto (Function.uncurry f) (l ×ˢ m) (𝓝 r)) :
    (Tendsto (fun x => liminf (f x) m) l (𝓝 r) ∧
      Tendsto (fun x => limsup (f x) m) l (𝓝 r)) ∧
    (Tendsto (fun y => liminf (fun x => f x y) l) m (𝓝 r) ∧
      Tendsto (fun y => limsup (fun x => f x y) l) m (𝓝 r)) := by
  refine ⟨iterated h, iterated (f := fun y x => f x y) ?_⟩
  exact h.comp (tendsto_snd.prodMk tendsto_fst)

/-- The sphere projection moments, including the zeroth. -/
def unifMoment (R : ℝ) (k : ℕ) : ℝ := if Even k then R ^ k / (k + 1) else 0

@[simp] theorem unifMoment_even (R : ℝ) (k : ℕ) :
    unifMoment R (2*k) = R^(2*k) / (2*(k:ℝ)+1) := by
  simp [unifMoment]

@[simp] theorem unifMoment_odd (R : ℝ) (k : ℕ) :
    unifMoment R (2*k+1) = 0 := by
  simp [unifMoment]

theorem moment_ratio {R : ℝ} {M : ℕ → ℕ → ℝ}
    (hp : 0 < R^2) (h : ∀ k, Tendsto (fun n => M n k) atTop (𝓝 (unifMoment R k))) :
    Tendsto (fun n => M n 4 / (M n 2)^2) atTop (𝓝 (9/5)) := by
  have h2 := h 2
  have h4 := h 4
  norm_num [unifMoment] at h2 h4
  have hr : (R^2 / 3)^2 ≠ 0 := by positivity
  have he : R^4 / 5 / (R^2 / 3)^2 = 9/5 := (div_eq_iff hr).mpr (by ring)
  exact he ▸ (h4.div (h2.pow 2) hr)

theorem pair_limit {q p : ℕ → ℝ} {R : ℝ}
    (h : Tendsto q atTop (𝓝 (R^2))) (hp : ∀ n, p n = 2 / 3 * q n)
    (hR : 81 / 10000 ≤ R^2) :
    Tendsto p atTop (𝓝 (2*R^2 / 3)) ∧ 54 / 10000 ≤ 2*R^2 / 3 := by
  refine ⟨?_, by linarith⟩
  rw [show 2*R^2 / 3 = 2 / 3 * R^2 by ring]
  exact (h.const_mul (2/3)).congr fun n => (hp n).symm

end Hubbard
