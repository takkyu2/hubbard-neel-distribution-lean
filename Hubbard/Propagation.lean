module

public import Hubbard.Meter

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square Window Finset
namespace Infrared

variable {L : ℕ} {I : Type} [Fintype I] [Nonempty I]
local notation "X" => Site L
local notation "N" => XY.volume L
local notation "C" => (Fintype.card I : ℝ)

variable (tiles : I ↪ Site L)

theorem all_sites (σ : Config X) (i j : X) :
    ∑ x, |Z σ x - Z (σ ∘ Equiv.swap i j) x| ≤ 2 := by
  have ht (x : X) : |Z σ x - Z (σ ∘ Equiv.swap i j) x| ≤
      (if x = i then (1:ℝ) else 0) + (if x = j then 1 else 0) := by
    have hh := abs_sub (Z σ x) (Z (σ ∘ Equiv.swap i j) x)
    rw [Z_abs,Z_abs] at hh
    split_ifs with hi hj hj
    · linarith
    · linarith
    · linarith
    · simp [Z,Equiv.swap_apply_of_ne_of_ne hi hj]
  refine (sum_le_sum (s:=univ) fun x _ => ht x).trans_eq ?_
  simp [sum_add_distrib];norm_num

omit [Nonempty I] in
theorem sensitivity (σ : Config X) (i j : X) :
    ∑ x : X, ((∑ k, Z σ (x+tiles k)) - ∑ k, Z (σ ∘ Equiv.swap i j) (x+tiles k))^2 ≤ 4*C := by
  let τ := σ ∘ Equiv.swap i j
  let f (x : X) := |Z σ x - Z τ x|
  have hn (x) : 0 ≤ f x := abs_nonneg _
  have hs : ∑ x, f x ≤ 2 := all_sites σ i j
  have hg (x : X) : ∑ k, f (x + tiles k) ≤ 2 := by
    let g (k : I) := x+tiles k
    have hi : Function.Injective g := fun _ _ h => tiles.injective (add_left_cancel h)
    change ∑ k, f (g k) ≤ 2
    rw [← sum_image hi.injOn]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hn k)).trans hs
  have hw (x : X) :
      ((∑ k, Z σ (x+tiles k)) - ∑ k, Z τ (x+tiles k))^2 ≤ 2 * ∑ k, f (x+tiles k) := by
    rw [← sum_sub_distrib,← sq_abs,sq]
    have ha := abs_sum_le_sum_abs (fun k => Z σ (x+tiles k)-Z τ (x+tiles k)) univ
    exact mul_le_mul (ha.trans (hg x)) ha (abs_nonneg _) (by norm_num)
  refine (sum_le_sum fun x _ => hw x).trans ?_
  rw [← mul_sum, sum_comm]
  have hb (k) : ∑ x, f (x + tiles k) ≤ 2 :=
    (Equiv.sum_comp (Equiv.addRight (tiles k)) f).trans_le hs
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun k _ => hb k)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [sum_const, card_univ,nsmul_eq_mul]
  ring

def width (I : Type) [Fintype I] : ℝ := Real.sqrt (Fintype.card I)

theorem card_pos : 0 < C := by positivity

theorem width_sq : (width I)^2 = C := Real.sq_sqrt (by positivity)

theorem width_one : 1 ≤ width I :=
  Real.le_sqrt_of_sq_le (by rw [one_pow];exact_mod_cast Fintype.card_pos (α:=I))

theorem width_pos : 0 < width I := zero_lt_one.trans_le width_one

def probe (σ : Config X) (x : X) := Window.block (Z σ) tiles x / width I

theorem probe_bound (σ : Config X) (x : X) : |probe tiles σ x| ≤ 1/2 / width I := by
  rw [probe,abs_div,abs_of_pos width_pos]
  exact div_le_div_of_nonneg_right ((Law.uniform I).abs_bound fun _ => (Z_abs σ _).le)
    width_pos.le

def device : Meter X X where
  out := probe tiles
  ok := fun σ x => (probe_bound tiles σ x).trans
    (div_le_self (by norm_num) width_one)

private theorem delta_eq (a b : ℝ) :
    (a/C/width I - b/C/width I)^2 = (a-b)^2/C^2/C := by
  rw [← sub_div,← sub_div,div_pow,div_pow,width_sq]

private theorem down {a b : ℝ} (hb : 0 < b) (h : a ≤ 4*b) :
    a/b^2/b ≤ 4/b^2 := by
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hb).mpr h) (sq_nonneg b)

theorem change : (device tiles).Change (4/C^2) := by
  intro σ i j
  have hc : 0 < C := card_pos
  have hh := sensitivity tiles σ i j
  simp only [device,probe,Window.block,avg_eq,delta_eq,← sum_div]
  exact down hc hh

def reverse (z i : X) : I ↪ X where
  toFun k := i - (z + tiles k)
  inj' := fun _ _ hh => tiles.injective (add_left_cancel (sub_right_injective hh))

def field (z : X) (r : ℝ) (η : X → Bool) (i : X) : ℝ :=
  r / C / width I * ∑ k, Probe.sign (η (reverse tiles z i k))

def response (z : X) (r : ℝ) (σ : Config X) (i : X) : ℝ :=
  r / C^2 * ∑ k, Window.block (Z σ) tiles (i - (z + tiles k))

theorem response_eq (z : X) (r : ℝ) (σ : Config X) (i : X) :
    ∑ η, Probe.amp ((device tiles).out σ) η ^2 * field tiles z r η i =
      response tiles z r σ i := by
  simp only [field,mul_left_comm (Probe.amp _ _ ^2) (r/C/width I),← mul_sum]
  simp only [mul_sum (s:=univ (α:=I))]
  rw [sum_comm]
  simp_rw [Probe.first ((device tiles).ok σ)]
  have ht (k : I) : reverse tiles z i k = i-(z+tiles k) := rfl
  simp only [device,probe,← sum_div,response,ht]
  have hw : 0 < width I := width_pos
  have hc : 0 < C := card_pos
  field_simp
  rw [width_sq]

theorem response_cost (z : X) (r : ℝ) (σ : Config X) (i : X) :
    ∑ η, Probe.amp ((device tiles).out σ) η ^2 * (field tiles z r η i)^2 ≤
      2*r^2/C^2 := by
  have hw : 0 < width I := width_pos
  have hc : 0 < C := card_pos
  have ha := Probe.aggregate ((device tiles).ok σ) (reverse tiles z i)
    (c:=1/2/width I) (probe_bound tiles σ) (by
      rw [div_pow,width_sq,mul_div_cancel₀ _ hc.ne'];norm_num)
  simp only [field,mul_pow,mul_left_comm (Probe.amp _ _ ^2) ((r/C/width I)^2),
    ← mul_sum]
  refine (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans_eq ?_
  rw [div_pow,width_sq]
  field_simp

theorem shift_convolution (f g : X → ℝ) (z : X) :
    (∑ i, (∑ k, f (i - (z+tiles k))) * g i) =
      C * ∑ x, f x * Window.block g tiles (x+z) := by
  have hc : 0 < C := card_pos
  have he (k : I) : ∑ i, f (i-(z+tiles k)) * g i =
      ∑ x, f x * g (x+z+tiles k) := by
    rw [← Equiv.sum_comp (Equiv.addRight (z+tiles k))
      (fun i => f (i-(z+tiles k))*g i)]
    simp only [Equiv.coe_addRight,add_sub_cancel_right,add_assoc]
  simp only [sum_mul,Window.block,avg_eq,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]
  simp_rw [he]
  rw [sum_comm]
  field_simp
  simp only [sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intros
  ring

def kernel (σ : Config X) (z : X) :=
  ∑ x, Window.block (Z σ) tiles x * Window.block (Z σ) tiles (x+z)

theorem response_diff (z : X) (r : ℝ) (σ : Config X) (a : Bool) :
    diff a (response tiles z r σ) σ =
      r / C * (kernel tiles σ z - kernel tiles σ (z + project L (step a))) := by
  let v := Window.block (Z σ) tiles
  let d := project L (step a)
  have hh (x) : Window.block (fun i => Z σ (i+d)) tiles (x+z) =
      v (x+(z+d)) := by
    exact congrArg (avg (A:=I)) (show (fun k => Z σ (x+z+tiles k+d)) =
      (fun k => Z σ (x+(z+d)+tiles k)) from funext fun k =>
        congrArg (Z σ) (by abel))
  simp only [diff,response,mul_sub,mul_assoc, sum_sub_distrib, ← mul_sum]
  rw [shift_convolution, shift_convolution tiles _ (fun i => Z σ (i+d))]
  simp_rw [hh]
  have hc : 0 < C := card_pos
  change r/C^2 * (C * kernel tiles σ z) - r/C^2 * (C * kernel tiles σ (z+d)) = _
  field_simp
  ring

theorem propagation (he : Even (L+3)) (a : Bool) (z : X) (r : ℝ) (φ : Wave X) :
    r / C * (val φ (fun σ => kernel tiles σ z) -
      val φ (fun σ => kernel tiles σ (z+project L (step a)))) ≤
        excess φ + N * ((8+r^2)/C^2) * mass φ := by
  have hh := (device tiles).readout φ he a (change tiles)
    (field tiles z r) (response tiles z r) (response_eq tiles z r) (response_cost tiles z r)
  simp only [response_diff] at hh
  have ht : 2 * (4 / C ^ 2) + 2 * r ^ 2 / C ^ 2 / 2 = (8+r^2)/C^2 := by ring
  rw [ht] at hh
  simp only [val,mul_sub,sum_sub_distrib,mul_left_comm (‖φ _‖^2) (r/C),← mul_sum] at hh ⊢
  exact hh

end Infrared
end Hubbard
