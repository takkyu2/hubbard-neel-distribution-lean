module

public import Hubbard.ScalarPowers

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {a δ : ℝ} {U : Finset ℕ} {s : Finset ℤ} {j : ℕ}

/-- The total width of any finite collection is controlled independently
of its size. The index zero contributes zero. -/
def step (a : ℝ) (j : ℕ) := a * (j:ℝ) ^ (-order⁻¹)

def band (k : ℤ) := ⌈|(k:ℝ)| ^ order⌉₊

def zone (k : ℤ) := Ico (band k) (2 * band k)

theorem zone_size (k : ℤ) : (zone k).card = band k := by
  rw [zone,Nat.card_Ico]
  omega

theorem step_nn (ha : 0 ≤ a) (j : ℕ) : 0 ≤ step a j := by unfold step; positivity

theorem step_choice (hd : 0 < δ) : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
    ∀ U : Finset ℕ, (∑ j ∈ U, step a j) ≤ δ := by
  have hs := Real.summable_nat_rpow.mpr (show -order⁻¹ < -1 by norm_num [order])
  let d := (∑' j : ℕ, (j:ℝ) ^ (-order⁻¹)) + 1
  have hd' : 0 < d := by
    unfold d
    exact add_pos_of_nonneg_of_pos (tsum_nonneg (fun j => by positivity)) one_pos
  refine ⟨min 1 (δ/d),by positivity,min_le_left _ _,fun U => ?_⟩
  simp only [step,← mul_sum]
  apply le_trans _ (show min 1 (δ/d) * d ≤ δ from
    (le_div_iff₀ hd').mp (min_le_right _ _))
  exact mul_le_mul_of_nonneg_left ((hs.sum_le_tsum U (by intros; positivity)).trans
    (le_add_of_nonneg_right zero_le_one)) (by positivity)

theorem admits_zone (hk : k ≠ 0) (hj : j ∈ zone k) :
    |(k:ℝ)| ≤ (j:ℝ)^order⁻¹ ∧ (j:ℝ)^order⁻¹ ≤ 16*|(k:ℝ)| := by
  have h : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hn := Real.one_le_rpow h order_pos.le
  obtain ⟨hl,hr⟩ := mem_Ico.mp hj
  have hl' := (Nat.le_ceil (|(k:ℝ)| ^ order)).trans (Nat.cast_le.mpr hl)
  have hb : (band k:ℝ) < |(k:ℝ)|^order + 1 := Nat.ceil_lt_add_one (by positivity)
  have hj' : (j:ℝ) ≤ 4 * |(k:ℝ)|^order := by
    have hh : (j:ℝ) < 2 * (band k:ℝ) := by exact_mod_cast hr
    linarith
  have he := Real.rpow_rpow_inv (abs_nonneg (k:ℝ)) order_pos.ne'
  refine ⟨he.symm.trans_le (Real.rpow_le_rpow (by positivity) hl' (inv_nonneg.mpr order_pos.le)),
    (Real.rpow_le_rpow (by positivity) hj' (inv_nonneg.mpr order_pos.le)).trans ?_⟩
  rw [Real.mul_rpow (by norm_num) (by positivity),he]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (show order⁻¹ ≤ (2:ℝ) by norm_num [order])).trans (by norm_num)

theorem step_angle (ha : 0 ≤ a) (ha' : a ≤ 1) (hk : k ≠ 0) (hj : j ∈ zone k) :
    a/16 ≤ |(k:ℝ) * step a j| ∧ |(k:ℝ) * step a j| ≤ 1 := by
  have hh : 0 < |(k:ℝ)| := by positivity
  have ⟨hl,hr⟩ := admits_zone hk hj
  have hm := hh.trans_le hl
  rw [abs_mul,abs_of_nonneg (step_nn ha _),step,Real.rpow_neg (by positivity),
    ← mul_assoc,← div_eq_mul_inv]
  exact ⟨(le_div_iff₀ hm).mpr (by nlinarith),(div_le_iff₀ hm).mpr (by nlinarith)⟩

theorem cos_step (ha : 0 ≤ a) (ha' : a ≤ 1) (hk : k ≠ 0) (hj : j ∈ zone k) :
    |Real.cos ((k:ℝ) * step a j)| ≤ Real.cos (a/16) := by
  have ⟨hl,hr⟩ := step_angle ha ha' hk hj
  rw [← Real.cos_abs,abs_of_pos (Real.cos_pos_of_mem_Ioo
    (show |(k:ℝ) * step a j| ∈ Set.Ioo _ _ from
      ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩))]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three]) hl

theorem step_rate (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ Real.cos (a/16) = Real.exp (-(2*ε)) := by
  have hh : 0 < Real.cos (a/16) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩
  have hl : Real.cos (a/16) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩
      ⟨by positivity,by linarith [Real.pi_gt_three]⟩ (by positivity)
  exact ⟨-(Real.log (Real.cos (a/16)))/2,by linarith [Real.log_neg hh hl],
    by rw [show -(2 * (-Real.log (Real.cos (a/16)) / 2)) = Real.log (Real.cos (a/16)) by ring,
      Real.exp_log hh]⟩

def damp (a : ℝ) (U : Finset ℕ) (k : ℤ) : ℂ :=
  ∏ j ∈ U, (Real.cos ((k:ℝ)*step a j):ℂ)

theorem damp_le (ha : 0 < a) (ha' : a ≤ 1) (hU : zone k ⊆ U)
    {ε : ℝ} (he : 0 < ε) (hc : Real.cos (a/16) = Real.exp (-(2*ε))) :
    ‖damp a U k‖ * tariff (2*ε) k ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk,tariff,damp]
  rw [damp,norm_prod]
  simp only [Complex.norm_real,Real.norm_eq_abs]
  have hf := fun (j : ℕ) => Real.abs_cos_le_one ((k:ℝ)*step a j)
  have hx : (∏ j ∈ U, |Real.cos ((k:ℝ) * step a j)|) ≤
      ∏ _j ∈ zone k, Real.cos (a/16) :=
    (prod_le_prod_of_subset_of_le_one₀ hU (fun _ _ => abs_nonneg _) (fun j _ _ => hf j)).trans
      (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ hj => cos_step ha.le ha' hk hj))
  refine (mul_le_mul_of_nonneg_right hx (zero_le_one.trans ((wave_law
    (by positivity : 0 ≤ 2*ε)).lower _))).trans ?_
  rw [prod_const,zone_size,hc,← Real.exp_nat_mul,tariff,cost,← Real.exp_add,Real.exp_le_one_iff]
  have hl : |(k:ℝ)|^order ≤ band k := Nat.le_ceil _
  nlinarith

/-- Uniformly small spatial displacements simultaneously damp an arbitrary
finite collection of integer frequencies. -/
theorem damp_all (hd : 0 < δ) : ∃ ε a : ℝ, 0 < ε ∧ 0 < a ∧
    ∀ s : Finset ℤ, ∃ U : Finset ℕ, (∑ j ∈ U, step a j) ≤ δ ∧
      ∀ k ∈ s, ‖damp a U k‖ * tariff (2*ε) k ≤ 1 := by
  obtain ⟨a,ha,ha',hs⟩ := step_choice hd
  obtain ⟨ε,he,hc⟩ := step_rate ha ha'
  exact ⟨ε,a,he,ha,fun s => ⟨s.biUnion zone,hs _,
    fun k hk => damp_le ha ha' (subset_biUnion_of_mem zone hk) he hc⟩⟩

end Hubbard.Trig
