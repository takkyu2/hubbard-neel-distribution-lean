module

public import Hubbard.WaveProjection

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}


theorem Envelope.collapse {G D : Type} [AddMonoid G] {χ : G → D → ℂ} {w : G → ℝ}
    {f : D → ℂ} {A : ℝ} (hf : Envelope χ w f A) (h : Law χ w) :
    ∃ (s : Finset G) (c : G → ℂ), f = (fun t => ∑ i ∈ s, c i * χ i t) ∧
      ∀ i ∈ s, ‖c i‖ * w i ≤ A := by
  obtain ⟨J,F,v,c,hc,rfl⟩ := hf
  let s := univ.image v
  let a := fun i => ∑ j with v j = i, c j
  refine ⟨s,a,?_,?_⟩
  · funext t
    refine (sum_fiberwise_of_maps_to (g:=v) (t:=s)
      (fun j hj => mem_image_of_mem _ hj) _).symm.trans ?_
    apply sum_congr rfl
    intro i _
    unfold a
    rw [sum_mul]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  · intro i _
    have hi := zero_le_one.trans (h.lower i)
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hi).trans ?_
    rw [sum_mul]
    refine le_trans ?_ hc
    have hb (j : J) (_ : j ∈ (univ : Finset J)) :=
      mul_nonneg (norm_nonneg (c j)) (zero_le_one.trans (h.lower (v j)))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun j => v j = i) univ)
      (fun j hj _ => hb j hj))
    exact sum_le_sum fun j hj => by rw [(mem_filter.mp hj).2]

def order : ℝ := 19/20

theorem order_pos : 0 < order := by norm_num [order]

theorem order_le : order ≤ 1 := by norm_num [order]

def cost (ε y : ℝ) := Real.exp (ε * y ^ order)

theorem cost_ge {ε : ℝ} (he : 0 ≤ ε) (hy : 0 ≤ y) : 1 ≤ cost ε y :=
  Real.one_le_exp (by positivity)

theorem cost_triangle {ε z : ℝ} (he : 0 ≤ ε) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (ha : z ≤ x+y) : cost ε z ≤ cost ε x * cost ε y := by
  simp only [cost,← Real.exp_add,← mul_add]
  exact Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hz ha
    order_pos.le).trans (Real.rpow_add_le_add_rpow hx hy order_pos.le order_le)) he

@[simp] theorem cost_zero (ε : ℝ) : cost ε 0 = 1 := by
  simp [cost,Real.zero_rpow order_pos.ne']

def tariff (ε : ℝ) (k : ℤ) := cost ε |(k:ℝ)|

variable {ε : ℝ}

theorem cost_sum (he : 0 < ε) : Summable (fun k : ℤ => (tariff ε k)⁻¹) := by
  have h : 1 < order * (3:ℕ) := by norm_num [order]
  have hs := (Real.summable_abs_int_rpow h).mul_left (6/ε^3)
  refine Summable.of_nonneg_of_le (f:=fun k : ℤ =>
      6 / ε^3 * |(k:ℝ)| ^ (-(order * (3:ℕ))) + if k = 0 then 1 else 0)
    (by intro k; unfold tariff cost; positivity) ?_ (hs.add ((hasSum_ite_eq (0:ℤ) (1:ℝ)).summable))
  intro k
  by_cases hk : k = 0
  · simp [hk,tariff]
    positivity
  have ht : 0 < |(k:ℝ)| := by positivity
  have hu := Real.pow_div_factorial_le_exp _
    (show 0 ≤ ε * |(k:ℝ)|^order by positivity) 3
  apply (inv_anti₀ (by positivity) hu).trans
  simp only [hk,↓reduceIte,add_zero,Real.rpow_neg ht.le,Real.rpow_mul_natCast ht.le,
    mul_pow,Nat.factorial]
  push_cast
  field_simp
  norm_num

theorem wave_law (he : 0 ≤ ε) : Law wave (tariff ε) := by
  refine ⟨wave_zero,wave_add,norm_wave,by simp [tariff],
    fun i => cost_ge he (abs_nonneg _),fun i j => ?_⟩
  exact cost_triangle he (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (by rw [Int.cast_add]; exact abs_add_le _ _)

def total (ε : ℝ) := ∑' k : ℤ, (tariff ε k)⁻¹

theorem sum_cost_le (he : 0 < ε) (s : Finset ℤ) :
    (∑ k ∈ s, (tariff ε k)⁻¹) ≤ total ε :=
  (cost_sum he).sum_le_tsum s (by intro k _;unfold tariff cost;positivity)

theorem total_ge (he : 0 < ε) : 1 ≤ total ε := by
  simpa [tariff] using sum_cost_le he {0}

theorem tariff_add (a b : ℝ) (k : ℤ) : tariff (a+b) k = tariff a k * tariff b k := by
  simp [tariff,cost,add_mul,Real.exp_add]

end Hubbard.Trig
