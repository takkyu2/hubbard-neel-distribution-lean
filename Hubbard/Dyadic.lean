module

public import Hubbard.Response

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square Electron Finset Window
namespace Infrared

variable {L : ℕ} {I : Type} [Fintype I] [Nonempty I]
local notation "X" => Site L
local notation "N" => XY.volume L
local notation "C" => (Fintype.card I : ℝ)

variable (ρ : Law (Config (Site L))) (tiles : I ↪ Site L)

/-- Local second moment with the origin averaged. -/
def S (ρ : Law (Config X)) (u : I → X) :=
  ρ.E (fun σ => avg fun x => (Window.block (Z σ) u x)^2)

def T (ρ : Law (Config X)) := ρ.E fun σ => (avg (Z σ))^2

theorem K_zero : K ρ tiles 0 = S ρ tiles := by
  simp only [K,S,kernel,add_zero,avg_eq,sq,XY.volume]
  simp only [div_eq_mul_inv,Law.mul_right]

theorem kernel_sum (σ : Config X) :
    ∑ z, kernel tiles σ z = (∑ x, Z σ x)^2 := by
  let f := Window.block (Z σ) tiles
  have hh (x : X) : ∑ z, f (x+z) = ∑ z, f z := Equiv.sum_comp (Equiv.addLeft x) f
  have ht := translated (Z σ) tiles
  rw [avg_eq,avg_eq] at ht
  have he : ∑ x, f x = ∑ x, Z σ x := (div_left_inj₀ (volume_pos L).ne').mp ht
  change ∑ z, ∑ x, f x * f (x+z) = _
  rw [sum_comm]
  simp only [← mul_sum,hh,← sum_mul,he,sq]

theorem K_whole : avg (K ρ tiles) = T ρ := by
  have hh : ∑ z, ρ.E (fun σ => kernel tiles σ z) =
      ρ.E (fun σ => (∑ x, Z σ x)^2) := by
    rw [← map_sum]
    exact congrArg ρ.E (funext fun σ => by simp only [Finset.sum_apply]; exact kernel_sum tiles σ)
  rw [avg_eq]
  simp only [K,← sum_div,hh,T,avg_eq,div_pow]
  simp only [div_eq_mul_inv, Law.mul_right, XY.volume]
  ring

def two {J : Type} (u : J → X) (p : X) (w : J × Bool) := u w.1 + if w.2 then p else 0

theorem block_two (u : I → X) (p x : X) (v : X → ℝ) :
    Window.block v (two u p) x =
      (Window.block v u x + Window.block v u (x+p))/2 := by
  simp only [Window.block,avg_eq,Fintype.sum_prod_type,Fintype.sum_bool,two,
    Bool.false_eq_true,ite_true,ite_false,add_zero,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat,sum_add_distrib]
  simp_rw [add_comm (u _) p,← add_assoc]
  ring

theorem square_two (f : X → ℝ) (p : X) :
    ∑ x, ((f x+f (x+p))/2)^2 =
      ((∑ x, (f x)^2) + ∑ x, f x*f (x+p))/2 := by
  have hh : ∑ x, (f (x+p))^2 = ∑ x, (f x)^2 :=
    Equiv.sum_comp (Equiv.addRight p) (fun x => (f x)^2)
  simp only [div_pow,add_sq,sum_add_distrib,← sum_div,mul_assoc,
    ← mul_sum,hh]
  ring

theorem S_two (p : X) : S ρ (two tiles p) = (S ρ tiles + K ρ tiles p)/2 := by
  have hh (σ : Config X) : avg (fun x => (Window.block (Z σ) (two tiles p) x)^2) =
      ((avg fun x => (Window.block (Z σ) tiles x)^2) + kernel tiles σ p / N)/2 := by
    simp only [avg_eq,block_two,kernel,XY.volume]
    rw [square_two (Window.block (Z σ) tiles) p]
    ring
  simp only [S,hh,K,div_eq_mul_inv,Law.mul_right,Law.add]

variable {ρ} {y : ℝ} (h : ShiftBound ρ y)

include h in
theorem walk (z : X) (a : Bool) (m : ℕ) :
    K ρ tiles z - K ρ tiles (z + m • project L (step a)) ≤
      m * (10 * (1/C + y)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ]
    linarith only [ih,h tiles (z+m • project L (step a)) a]

theorem coordinates (z : X) :
    z.1.val • project L (step false) + z.2.val • project L (step true) = z := by
  ext <;> simp [step,project,nsmul_eq_mul]

include h in
theorem last (hy : 0 ≤ y) :
    S ρ tiles - T ρ ≤ 2 * (L+3:ℝ) * (10 * (1/C + y)) := by
  have he (z : X) : K ρ tiles 0 - K ρ tiles z ≤
      2 * (L+3:ℝ) * (10 * (1/C + y)) := by
    have h₁ := walk tiles h 0 false z.1.val
    have h₂ := walk tiles h (z.1.val • project L (step false)) true z.2.val
    rw [zero_add] at h₁
    rw [coordinates z] at h₂
    have hx : (z.1.val:ℝ) + z.2.val ≤ 2 * (L+3:ℝ) := by
      exact_mod_cast (show z.1.val + z.2.val ≤ 2 * (L+3) by
        have hl := z.1.val_lt
        have hr := z.2.val_lt
        omega)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hx
      (show 0 ≤ 10*(1/C+y) by positivity)]
  have hh := (Law.uniform X).mon (show (fun z => K ρ tiles 0 - K ρ tiles z) ≤
      (fun _ => 2 * (L+3:ℝ) * (10 * (1/C + y))) from he)
  rw [Law.sub,Law.const,Law.const,K_zero] at hh
  rw [← K_whole ρ tiles]
  exact hh

include h in
theorem enlarge (a : Bool) (m : ℕ) :
    S ρ tiles - S ρ (two tiles (m • project L (step a))) ≤
      m * (5 * (1/C+y)) := by
  have hh := walk tiles h 0 a m
  rw [zero_add,K_zero] at hh
  rw [S_two]
  linarith only [hh]

def Fit (u : I → X) (m n : ℕ) :=
  ∀ i, (u i).1.val < m ∧ (u i).2.val < n

def axis (a : Bool) (z : X) : Coord L := if a then z.2 else z.1

theorem axis_step (z : X) (m : ℕ) (a : Bool) :
    axis a (z + m • project L (step a)) = axis a z + (m:Coord L) ∧
    axis (!a) (z + m • project L (step a)) = axis (!a) z := by
  cases a <;> simp [axis,project,step,nsmul_eq_mul]

private theorem high {m : ℕ} (h : m + m ≤ L+3) (z : Coord L) (hz : z.val < m) :
    (z+(m:Coord L)).val = z.val + m := by
  have hb : (m:Coord L).val = m := ZMod.val_natCast_of_lt (by omega)
  rw [ZMod.val_add_of_lt (by omega),hb]

omit [Fintype I] [Nonempty I] in
theorem grow (a : Bool) {m n : ℕ} (hm : m+m ≤ L+3)
    (hi : ∀ i, (axis a (tiles i)).val < m ∧ (axis (!a) (tiles i)).val < n) :
    ∃ v : I × Bool ↪ X, (⇑v = two tiles (m • project L (step a))) ∧
      ∀ i, (axis a (v i)).val < m+m ∧ (axis (!a) (v i)).val < n := by
  let g := two tiles (m • project L (step a))
  have ht (i : I) : (axis a (g (i,true))).val = (axis a (tiles i)).val + m ∧
      axis (!a) (g (i,true)) = axis (!a) (tiles i) := by
    simp only [g,two,ite_true,(axis_step _ m a).1,(axis_step _ m a).2,
      high hm _ (hi i).1,and_self]
  have hf (i : I) : g (i,false) = tiles i := by simp [g,two]
  have he (i j : I) : g (i,true) ≠ g (j,false) := by
    intro he
    have hv := (ht i).1
    rw [he,hf] at hv
    have hj := (hi j).1
    omega
  have hj : Function.Injective g := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c
    · rw [hf,hf] at h
      rw [tiles.injective h]
    · exact (he j i h.symm).elim
    · exact (he i j h).elim
    · have hx : i = j := tiles.injective (add_right_cancel h)
      rw [hx]
  refine ⟨⟨g,hj⟩,rfl,?_⟩
  rintro ⟨i,b⟩
  change (axis a (g (i,b))).val < m+m ∧ (axis (!a) (g (i,b))).val < n
  have h := hi i
  cases b
  · rw [hf]
    exact ⟨by omega,h.2⟩
  rw [(ht i).1,(ht i).2]
  exact ⟨by omega,h.2⟩

include h in
theorem square_grow {m : ℕ} (hm : m+m ≤ L+3) (hi : Fit tiles m m) :
    ∃ w : (I × Bool) × Bool ↪ X, Fit w (m+m) (m+m) ∧
    S ρ tiles - S ρ w ≤ m * (10 * (1/C + y)) := by
  obtain ⟨v,hv,hf⟩ := grow tiles false (n:=m) hm hi
  obtain ⟨w,hw,hg⟩ := grow v true (n:=m+m) hm (fun i => (hf i).symm)
  refine ⟨w,fun i => (hg i).symm,?_⟩
  have ha := enlarge tiles h false m
  have hb := enlarge v h true m
  rw [← hv] at ha
  rw [← hw,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at hb
  have hc : 1/(C*2) ≤ 1/C :=
    one_div_le_one_div_of_le card_pos (by linarith only [show 0 < C from card_pos])
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) m)]

private theorem first_estimate {a b c m l y : ℝ} (hm : 0 < m)
    (h₁ : a - b ≤ m*(10*(1/m^2+y)))
    (h₂ : b - c ≤ 40/(m+m) + 10*(3*l-(m+m))*y) :
    a - c ≤ 40/m + 10*(3*l-m)*y := by
  have he : m*(10*(1/m^2+y)) + (40/(m+m) + 10*(3*l-(m+m))*y) =
      30/m + 10*(3*l-m)*y := by field_simp; ring
  linarith only [h₁,h₂,he,div_le_div_of_nonneg_right (show (30:ℝ) ≤ 40 by norm_num) hm.le]

private theorem terminal_estimate {m l y : ℝ} (hm : 0 < m) (hy : 0 ≤ y)
    (hl : m ≤ l) (ht : l ≤ m+m) :
    2*l*(10*(1/m^2+y)) ≤ 40/m + 10*(3*l-m)*y := by
  have he : 20*l*(1/m^2) ≤ 40/m := by field_simp;linarith only [ht]
  linarith only [he,mul_le_mul_of_nonneg_right hl hy]

include h in
theorem dyadic_aux (hy : 0 ≤ y) {m : ℕ} (hm : 0 < m) (hl : m ≤ L+3)
    (hi : Fit tiles m m) (hc : Fintype.card I = m^2)
    (fuel : ℕ) (hf : L+3 ≤ m+fuel) :
    S ρ tiles - T ρ ≤ 40/(m:ℝ) + 10*(3*(L+3:ℝ)-m)*y := by
  induction fuel generalizing m I with
  | zero =>
    have hz := last tiles h hy
    rw [hc,Nat.cast_pow] at hz
    exact hz.trans (terminal_estimate (by positivity) hy (by exact_mod_cast hl)
      (by exact_mod_cast (show L+3 ≤ m+m by omega)))
  | succ n ih =>
    by_cases hh : m+m ≤ L+3
    · obtain ⟨w,hw,he⟩ := square_grow tiles h hh hi
      have hcard : Fintype.card ((I × Bool) × Bool) = (m+m)^2 := by
        rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,hc]
        ring
      have hd := ih w (by omega) hh hw hcard (by omega)
      rw [hc,Nat.cast_pow] at he
      rw [Nat.cast_add] at hd
      exact first_estimate (by positivity) he hd
    have hz := last tiles h hy
    rw [hc,Nat.cast_pow] at hz
    exact hz.trans (terminal_estimate (by positivity) hy (by exact_mod_cast hl)
      (by exact_mod_cast (show L+3 ≤ m+m by omega)))

include h in
theorem dyadic (hy : 0 ≤ y) {m : ℕ} (hm : 0 < m) (hl : m ≤ L+3)
    (hi : Fit tiles m m) (hc : Fintype.card I = m^2) :
    S ρ tiles - T ρ ≤ 40/(m:ℝ) + 30*(L+3:ℝ)*y := by
  have hh := dyadic_aux tiles h hy hm hl hi hc (L+3) (by omega)
  linarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hy]

end Infrared
end Hubbard
