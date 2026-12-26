module

public import XXZ.Model
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard

/-- A single classical measurement. There is no common sample space assumption for
noncommuting components. -/
structure Law (Ω : Type) where
  E : (Ω → ℝ) →ₗ[ℝ] ℝ
  mon : Monotone E
  unit : E (fun _ => 1) = 1

namespace Law

variable {Ω G I : Type}

def ofWeights [Fintype Ω] (p : Ω → ℝ) (hn : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) : Law Ω where
  E := {
    toFun := fun f => ∑ x, p x * f x
    map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c f
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm .. }
  mon := fun _ _ h => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hn i)
  unit := by simpa using hp

def uniform (G : Type) [Fintype G] [Nonempty G] : Law G :=
  ofWeights (fun _ => (Fintype.card G : ℝ)⁻¹) (fun _ => by positivity)
    (by simp [Fintype.card_ne_zero])

variable (ρ : Law Ω)

@[simp] theorem const (c : ℝ) : ρ.E (fun _ => c) = c := by
  simpa [ρ.unit, Pi.smul_def, Function.comp_def] using
    (map_smul ρ.E c (fun _ => (1:ℝ)))

theorem add (f g : Ω → ℝ) : ρ.E (fun i => f i + g i) = ρ.E f + ρ.E g :=
  map_add ρ.E f g

theorem sub (f g : Ω → ℝ) : ρ.E (fun i => f i - g i) = ρ.E f - ρ.E g :=
  map_sub ρ.E f g

theorem mul (c : ℝ) (f : Ω → ℝ) : ρ.E (fun i => c * f i) = c * ρ.E f :=
  map_smul ρ.E c f

theorem mul_right (c : ℝ) (f : Ω → ℝ) : ρ.E (fun i => f i * c) = ρ.E f * c := by
  simpa only [mul_comm c] using ρ.mul c f

theorem square (f : Ω → ℝ) : ρ.E f ^ 2 ≤ ρ.E fun i => f i ^ 2 := by
  have he := ρ.mon (show (fun _ => (0:ℝ)) ≤ fun i => f i ^ 2 - (2 * ρ.E f) * f i + ρ.E f ^ 2
    from fun i => by nlinarith [sq_nonneg (f i - ρ.E f)])
  rw [ρ.const, ρ.add, ρ.sub, ρ.mul, ρ.const] at he
  linarith

theorem deviation (f g : Ω → ℝ) (h : ρ.E (fun i => f i * g i) = ρ.E (fun i => g i ^ 2)) :
    ρ.E (fun i => (f i - g i)^2) = ρ.E (fun i => f i ^ 2) - ρ.E (fun i => g i ^ 2) := by
  have he (i) : (f i - g i)^2 = f i ^ 2 - 2 * (f i * g i) + g i ^ 2 := by ring
  simp_rw [he]
  rw [ρ.add,ρ.sub,ρ.mul,h]
  ring

theorem power (k : ℕ) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x^k-y^k| ≤ k * |x-y| := by
  refine (abs_pow_sub_pow_le x y k).trans ?_
  rw [mul_comm (k:ℝ)]
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) (max_le hx hy))

theorem power_deviation (f g : Ω → ℝ) (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) (k : ℕ) :
    (ρ.E (fun i => f i ^ k) - ρ.E (fun i => g i ^ k)) ^ 2 ≤
      (k:ℝ)^2 * ρ.E (fun i => (f i - g i)^2) := by
  rw [← ρ.sub, ← ρ.mul]
  refine (ρ.square _).trans (ρ.mon fun i => ?_)
  rw [← mul_pow, ← sq_abs (f i ^ k - g i ^ k), ← sq_abs ((k:ℝ) * (f i - g i)),
    abs_mul, Nat.abs_cast]
  exact pow_le_pow_left₀ (abs_nonneg _) (power k (hf i) (hg i)) _

def prod (σ : Law G) : Law (Ω × G) where
  E := {
    toFun := fun f => ρ.E (fun i => σ.E (fun j => f (i,j)))
    map_add' := by intros; simp only [Pi.add_apply, σ.add, ρ.add]
    map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, σ.mul, ρ.mul] }
  mon := fun _ _ h => ρ.mon fun i => σ.mon fun j => h (i,j)
  unit := by simp

theorem prod_eval (σ : Law G) (f : Ω × G → ℝ) :
    (ρ.prod σ).E f = ρ.E fun i => σ.E fun j => f (i,j) := rfl

theorem abs_bound {f : Ω → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) : |ρ.E f| ≤ c := by
  rw [abs_le]
  exact ⟨(ρ.const (-c)).symm.trans_le (ρ.mon fun i => (abs_le.mp (h i)).1),
    (ρ.mon (show f ≤ (fun _ => c) from fun i => (abs_le.mp (h i)).2)).trans_eq (ρ.const c)⟩

end Law

namespace Window

variable {Ω G I : Type} [Fintype G] [AddGroup G] [Fintype I] [Nonempty I]

def avg {A : Type} [Fintype A] [Nonempty A] (v : A → ℝ) : ℝ := (Law.uniform A).E v

theorem avg_eq {A : Type} [Fintype A] [Nonempty A] (v : A → ℝ) :
    avg v = (∑ i, v i) / (Fintype.card A : ℝ) := by
  change (∑ i, (Fintype.card A : ℝ)⁻¹ * v i) = _
  rw [← Finset.mul_sum, div_eq_inv_mul]

/-- The map need not be injective, even when the translated window wraps around the torus. -/
def block (v : G → ℝ) (u : I → G) (x : G) := avg fun i => v (x + u i)

theorem translated (v : G → ℝ) (u : I → G) : avg (block v u) = avg v := by
  simp only [block,avg_eq,← Finset.sum_div]
  rw [Finset.sum_comm]
  have h (i) : ∑ x, v (x + u i) = ∑ x, v x := Equiv.sum_comp (Equiv.addRight (u i)) v
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by positivity : (Fintype.card I:ℝ) ≠ 0)]

def whole {A : Type} [Fintype A] [Nonempty A] (ρ : Law Ω) (v : Ω → A → ℝ) (k : ℕ) := ρ.E fun w => (avg (v w)) ^ k
def localMean (ρ : Law Ω) (v : Ω → G → ℝ) (u : I → G) (k : ℕ) :=
  ρ.E fun w => avg fun x => (block (v w) u x) ^ k

variable (ρ : Law Ω) (v : Ω → G → ℝ) (u : I → G)

theorem cross :
    (ρ.prod (Law.uniform G)).E (fun z => block (v z.1) u z.2 * avg (v z.1)) =
    (ρ.prod (Law.uniform G)).E (fun z => (avg (v z.1))^2) := by
  rw [Law.prod_eval, Law.prod_eval]
  refine congrArg ρ.E (funext fun w => ?_)
  dsimp only
  rw [Law.mul_right, Law.const, sq]
  exact congrArg (· * _) (translated (v w) u)

theorem deviation :
    (ρ.prod (Law.uniform G)).E (fun z => (block (v z.1) u z.2 - avg (v z.1))^2) =
      localMean ρ v u 2 - whole ρ v 2 := by
  rw [Law.deviation _ _ _ (cross ρ v u)]
  simp only [Law.prod_eval, Law.const]
  rfl

theorem power_deviation (h : ∀ w x, |v w x| ≤ 1) (k : ℕ) :
    (localMean ρ v u k - whole ρ v k)^2 ≤
      (k:ℝ)^2 * (localMean ρ v u 2 - whole ρ v 2) := by
  have ht := (ρ.prod (Law.uniform G)).power_deviation
    (fun z => block (v z.1) u z.2) (fun z => avg (v z.1))
    (fun z => (Law.uniform I).abs_bound fun i => h z.1 (z.2 + u i))
    (fun z => (Law.uniform G).abs_bound (h z.1)) k
  rw [deviation] at ht
  simp only [Law.prod_eval, Law.const] at ht
  exact ht

/-- If both translated second moments are independent of the origin, one window suffices. -/
theorem fixed_origin (h : ∀ x, ρ.E (fun w => (block (v w) u x - avg (v w))^2) =
      ρ.E (fun w => (block (v w) u 0 - avg (v w))^2))
    (h' : ∀ x, ρ.E (fun w => block (v w) u x ^ 2) = ρ.E (fun w => block (v w) u 0 ^ 2)) :
    ρ.E (fun w => (block (v w) u 0 - avg (v w))^2) =
      ρ.E (fun w => block (v w) u 0 ^ 2) - whole ρ v 2 := by
  have ha (f : Ω → G → ℝ) (hf : ∀ x, ρ.E (fun w => f w x) = ρ.E (fun w => f w 0)) :
      ρ.E (fun w => avg (f w)) = ρ.E (fun w => f w 0) := by
    have he : (fun w => avg (f w)) = (Fintype.card G:ℝ)⁻¹ • ∑ x, (fun w => f w x) := by
      funext w
      rw [avg_eq, Pi.smul_apply, Finset.sum_apply, div_eq_inv_mul, smul_eq_mul]
    rw [he, map_smul, map_sum]
    simp [hf, Fintype.card_ne_zero]
  have hd := deviation ρ v u
  change ρ.E (fun w => avg (fun x => (block (v w) u x - avg (v w))^2)) =
    ρ.E (fun w => avg (fun x => block (v w) u x ^ 2)) - _ at hd
  rwa [ha _ h,ha _ h'] at hd

def TwistedTI : Prop :=
  ∀ x : G, ∃ s : ℝ, s^2 = 1 ∧ ∀ f : (G → ℝ) → ℝ,
    ρ.E (fun w => f (fun y => s * v w (x+y))) = ρ.E (fun w => f (v w))

theorem fixed_origin_of_ti (h : TwistedTI ρ v) :
    ρ.E (fun w => (block (v w) u 0 - avg (v w))^2) =
      ρ.E (fun w => block (v w) u 0 ^ 2) - whole ρ v 2 := by
  have hb (x : G) (s : ℝ) (w : Ω) :
      block (fun y => s * v w (x+y)) u 0 = s * block (v w) u x := by
    simp only [block,avg,zero_add,Law.mul]
  have hv (x : G) (s : ℝ) (w : Ω) : avg (fun y => s * v w (x+y)) = s * avg (v w) := by
    rw [avg,Law.mul]
    change s * avg (fun y => v w (x+y)) = _
    rw [avg_eq,avg_eq]
    exact congrArg (fun r => s * (r / (Fintype.card G:ℝ))) (Equiv.sum_comp (Equiv.addLeft x) (v w))
  apply fixed_origin ρ v u
  · intro x
    obtain ⟨s,hs,he⟩ := h x
    have t := he fun f => (block f u 0 - avg f)^2
    simpa only [hb,hv,← mul_sub,mul_pow,hs,one_mul] using t
  intro x
  obtain ⟨s,hs,he⟩ := h x
  have t := he fun f => (block f u 0)^2
  simpa only [hb,mul_pow,hs,one_mul] using t

/-- The order of the two limits is explicit. Only the whole-box second moment is required. -/
theorem transfer {W : ℕ → ℕ → ℕ → ℝ} {M B : ℕ → ℕ → ℝ} {m : ℕ → ℝ}
    (hd : ∀ b k, ∀ᶠ n in atTop, (W n b k - M n k)^2 ≤
      (k:ℝ)^2 * (W n b 2 - M n 2))
    (hw : ∀ b k, Tendsto (fun n => W n b k) atTop (𝓝 (B b k)))
    (hb : ∀ k, Tendsto (fun b => B b k) atTop (𝓝 (m k)))
    (h2 : Tendsto (fun n => M n 2) atTop (𝓝 (m 2))) (k : ℕ) :
    Tendsto (fun n => M n k) atTop (𝓝 (m k)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : Tendsto (fun b => (k:ℝ)^2 * (B b 2 - m 2)) atTop (𝓝 0) := by
    simpa using (((hb 2).sub_const (m 2)).const_mul ((k:ℝ)^2))
  have ep : 0 < ε/3 := by positivity
  obtain ⟨b,hb1,hb2⟩ := (((Metric.tendsto_nhds.mp (hb k)) _ ep).and
    (he.eventually (gt_mem_nhds (pow_pos ep 2)))).exists
  have hl := (((hw b 2).sub h2).const_mul ((k:ℝ)^2)).eventually (gt_mem_nhds hb2)
  filter_upwards [hd b k, hl, (Metric.tendsto_nhds.mp (hw b k)) _ ep] with n hn hl' ht
  rw [Real.dist_eq, abs_lt] at ht hb1 ⊢
  have hsq : (W n b k - M n k)^2 < (ε/3)^2 := hn.trans_lt hl'
  have hdiff : |W n b k - M n k| < ε/3 :=
    (sq_lt_sq.mp hsq).trans_eq (abs_of_pos ep)
  rw [abs_lt] at hdiff
  constructor <;> linarith


/-- A coupling of two diagonal measurements suffices. Reset choices at different sites
need not be independent. Repeated indices are included without a counting error. -/
theorem reset {X : Type} [Fintype X] [Nonempty X] (v w d : Ω → X → ℝ)
    (hv : ∀ i x, |v i x| ≤ 1) (hw : ∀ i x, |w i x| ≤ 1)
    (hd : ∀ i x, |v i x - w i x| ≤ d i x) (k : ℕ) :
    |whole ρ v k - whole ρ w k| ≤ (k:ℝ) * ρ.E (fun i => avg (d i)) := by
  have he (i : Ω) : |avg (v i) - avg (w i)| ≤ avg (d i) := by
    have hi (x) := abs_le.mp (hd i x)
    rw [avg,avg,avg,← Law.sub,abs_le]
    constructor
    · have ha := (Law.uniform X).mon (show (fun x => (-1:ℝ)*d i x) ≤
          (fun x => v i x - w i x) from fun x => by simpa using (hi x).1)
      rwa [Law.mul,neg_one_mul] at ha
    exact (Law.uniform X).mon fun x => (hi x).2
  have hi (i : Ω) : |avg (v i) ^ k - avg (w i) ^ k| ≤ k * avg (d i) :=
    (Law.power k ((Law.uniform X).abs_bound (hv i)) ((Law.uniform X).abs_bound (hw i))).trans
      (mul_le_mul_of_nonneg_left (he i) (Nat.cast_nonneg _))
  rw [whole,whole,← ρ.sub,← ρ.mul,abs_le]
  constructor
  · rw [← neg_one_mul,← ρ.mul]
    apply ρ.mon
    intro i
    simpa using (abs_le.mp (hi i)).1
  exact ρ.mon fun i => (abs_le.mp (hi i)).2

end Window
end Hubbard
