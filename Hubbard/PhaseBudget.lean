module

public import Hubbard.Carrier

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {X D : Type} {Y : Finset X} {b σ : ℝ} {f : D → X → ℝ}

/-- A frequency carries an explicit upper bound on its total absolute
coefficients, simultaneously bounding each site by b times that amount. -/
def budget (Y : Finset X) (b : ℝ) : AddSubmonoid ((X → ℝ) × ℝ) where
  carrier := {a | 0 ≤ a.2 ∧ (∑ i ∈ Y, |a.1 i|) ≤ a.2 ∧
    ∀ i ∈ Y, |a.1 i| ≤ b*a.2}
  zero_mem' := by simp
  add_mem' := by
    rintro a d ⟨ha,h₁,h₂⟩ ⟨hd,g₁,g₂⟩
    refine ⟨add_nonneg ha hd,?_,?_⟩
    · exact (sum_le_sum (s:=Y) fun i _ => abs_add_le (a.1 i) (d.1 i)).trans
        ((sum_add_distrib).trans_le (add_le_add h₁ g₁))
    intro i hi
    exact (abs_add_le _ _).trans ((add_le_add (h₂ i hi) (g₂ i hi)).trans_eq (mul_add _ _ _).symm)

abbrev Freq (Y : Finset X) (b : ℝ) := ↥(budget Y b)

def value (f : D → X → ℝ) (v : Freq Y b) (t : D) : ℂ :=
  exp (((∑ i ∈ Y, v.val.1 i * f t i : ℝ):ℂ) * I)

def price (σ : ℝ) (v : Freq Y b) : ℝ := cost σ v.val.2

theorem Freq.nonneg (v : Freq Y b) : 0 ≤ v.val.2 := v.property.1

theorem Freq.mass (v : Freq Y b) : (∑ i ∈ Y, |v.val.1 i|) ≤ v.val.2 :=
  v.property.2.1

theorem Freq.max (v : Freq Y b) (i : X) (hi : i ∈ Y) : |v.val.1 i| ≤ b*v.val.2 :=
  v.property.2.2 i hi

theorem law (hσ : 0 ≤ σ) (f : D → X → ℝ) :
    Law (value (Y:=Y) (b:=b) f) (price σ) := by
  refine ⟨?_,?_,fun _ _ => norm_exp_ofReal_mul_I _,cost_zero _,
    fun v => cost_ge hσ v.nonneg,fun a d =>
    cost_triangle hσ a.nonneg d.nonneg (a+d).nonneg le_rfl⟩
  · intro t
    simp [value]
  intro a d t
  simp [value,add_mul,sum_add_distrib,exp_add]

structure Normal (Y : Finset X) (b : ℝ) (a : X → ℝ) : Prop where
  full : (∑ i ∈ Y, |a i|) ≤ 1
  small : ∀ i ∈ Y, |a i| ≤ b

variable {a : X → ℝ}

def Normal.frequency (h : Normal Y b a) (k : ℤ) : Freq Y b :=
  ⟨(fun i => (k:ℝ) * a i, |(k:ℝ)|),abs_nonneg _,by
    simp only [abs_mul,← mul_sum]
    exact mul_le_of_le_one_right (abs_nonneg _) h.full,by
    intro i hi
    simp only [abs_mul]
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (h.small i hi) (abs_nonneg _)⟩

theorem Normal.carrier (h : Normal Y b a) (f : D → X → ℝ) (σ : ℝ) :
    Carrier (value (Y:=Y) (b:=b) f) (price σ) σ (fun t => ∑ i ∈ Y, a i * f t i) := by
  refine ⟨h.frequency,?_,fun _ => le_rfl⟩
  intro k t
  simp only [value,frequency,wave,mul_assoc,← mul_sum,ofReal_mul,ofReal_intCast]

theorem Normal.shrink (h : Normal Y b a) {s : ℝ} (hs : |s| ≤ 1) :
    Normal Y b (fun i => s * a i) := by
  constructor
  · simp only [abs_mul,← mul_sum]
    exact (mul_le_of_le_one_right (abs_nonneg _) h.full).trans hs
  intro i hi
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (h.small i hi)

theorem Normal.average (h : Normal Y b a) (f : D → X → ℝ) (σ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    Carrier (value (Y:=Y) (b:=b) f) (price σ) σ
      (fun t => s * (∑ i ∈ Y, a i * f t i)) := by
  simpa only [mul_assoc,← mul_sum] using (h.shrink hs).carrier f σ

end Hubbard.Trig
