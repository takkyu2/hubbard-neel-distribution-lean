module

public import Hubbard.FieldRecord

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Readout Electron.Exchange Record Rotations LocalTurn
namespace Signal
variable {L : ℕ} {he : Even (L+3)} {p : ProbabilityMeasure Axis}
    {a : Mixed.V3} {g : Site L → ℝ} {S : Finset (Site L)}
    {m d b t u c : ℝ} {φ ψ : Ket (Site L)}
local notation "Y" => Site L
local notation "ω" => spinOrder (Site L)
open LocalTurn.Patch
variable {ι κ : Type} {T B : ℕ} {F : Finset ι} {x : ι → Site L}
  {I : ι → Finset κ} {y : ι → κ → Site L} {s : ι → κ → ℕ}
  {n τ : ℝ}

def tiles (F : Finset ι) (I : ι → Finset κ) (y : ι → κ → Y) (s : ι → κ → ℕ) :=
  F.biUnion (pieces I y s)

def toll (F : Finset ι) (I : ι → Finset κ) (y : ι → κ → Y) (s : ι → κ → ℕ) (g : Y → ℝ) :=
  ∑ i ∈ F, Patch.charge I y s g i

structure Balanced (F : Finset ι) (T : ℕ) (x : ι → Y) (I : ι → Finset κ)
    (y : ι → κ → Y) (s : ι → κ → ℕ) (g : Y → ℝ) (n d : ℝ) : Prop where
  plan : Tiling F T x I y s
  side : 1 ≤ d
  count : 0 ≤ n
  amp : ∀ z, |g z| ≤ 1/d^2
  outside : ∀ z ∉ tiles F I y s, g z = 0
  zero : ∀ i ∈ F, ∀ j ∈ I i, ∑ z ∈ Tile.points (y i j) (s i j), g z = 0
  area : ((tiles F I y s).card:ℝ) ≤ 4*n*d^2
  price : toll F I y s g ≤ 16*n

theorem Balanced.mass (h : Balanced F T x I y s g n d) :
    (∑ i, |g i|) ≤ 4*n := by
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one h.side
  have hz (i : Y) (_ : i ∈ (univ : Finset Y)) (hi : i ∉ tiles F I y s) : |g i| = 0 :=
    by rw [h.outside i hi,abs_zero]
  rw [← sum_subset (subset_univ _) hz]
  apply (sum_le_card_nsmul _ _ _ fun i _ => h.amp i).trans
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h.area (by positivity : 0 ≤ 1/d^2)).trans_eq (by field_simp)

theorem Balanced.space (h : Balanced F T x I y s g n d) :
    ((Halo.grow (tiles F I y s) 1).card:ℝ) ≤ 36*n*d^2 :=
  space_size.trans (by linarith only [h.area])

theorem field_scale (φ : Ket Y) (a : Mixed.V3) (g : Y → ℝ) (c : ℝ) :
    momentField φ a (fun z => c * g z) = c * momentField φ a g := by
  simp only [momentField,mul_sum,mul_assoc]

theorem toll_scale (F : Finset ι) (I : ι → Finset κ) (y : ι → κ → Y)
    (s : ι → κ → ℕ) (g : Y → ℝ) (c : ℝ) :
    toll F I y s (fun z => c * g z) = c^2 * toll F I y s g := by
  simp only [toll,Patch.charge,mul_pow,mul_sum,mul_left_comm (c^2)]

theorem Balanced.scaled (h : Balanced F T x I y s g n d) (hc : 0 ≤ c) (hc' : c ≤ 1) (z : Y) :
    |c * g z| ≤ 1 := by
  have hd : 1 ≤ d^2 := one_le_pow₀ h.side
  rw [abs_mul,abs_of_nonneg hc]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc').trans
    ((h.amp z).trans (div_le_self (by norm_num) hd))

theorem Balanced.energy (h : Balanced F T x I y s g n d) (ha : Direction a)
    (hT : 4 ≤ T) (hb : T ≤ B) (hL : 12*B ≤ L+3) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ht : 0 < t) (hu : 0 < u) (hg : Ground (squareBox he) ω t u ψ)
    (hn : XY.mass φ = 1) (hf : Half ω φ) :
    t^2/u * (c * momentField φ a g - (1952*c^2*n +
        F.card * (principal 1 * (Real.log T)^2 + reserve B 1 * (t/u)))) ≤
      Electron.energy (squareBox he) ω t u φ - Electron.energy (squareBox he) ω t u ψ := by
  have hh := separating hT hb hL h.plan zero_le_one (h.scaled hc hc')
    (fun z hz => by rw [h.outside z hz,mul_zero])
    (fun i hi j hj => by rw [← mul_sum,h.zero i hi j hj,mul_zero]) ht hu hg hn hf ha
  rw [field_scale,← show toll F I y s (fun z => c * g z) =
    ∑ i ∈ F, Patch.charge I y s (fun z => c * g z) i from rfl,toll_scale] at hh
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h.price (sq_nonneg c)]

def action (c d : ℝ) (g : Y → ℝ) (a : Mixed.V3) (r : Space Y) := c*d*sample g a r

@[fun_prop] theorem action_cont (c d : ℝ) (g : Y → ℝ) (a : Mixed.V3) :
    Continuous (action c d g a) := continuous_const.mul (sample_cont _ _)

theorem Balanced.action_slope (h : Balanced F T x I y s g n d)
    (he : Even (L+3)) (ha : Direction a) (hc : 0 < c) :
    Slope (squareBox he) (Halo.grow (tiles F I y s) 1) (action c d g a) (6*c/d) := by
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one h.side
  have hs := (sample_slope he ha h.amp h.outside).smul (c*d)
  rw [abs_of_pos (by positivity : 0 < c*d),show c*d*(6*(1/d^2)) = 6*c/d by field_simp] at hs
  exact hs

theorem error_sum {V W : ℝ} (hd : 1 ≤ d) (hn : 0 ≤ n) (hc : 0 < c)
    (hv : V ≤ 36*n*d^2) (hw : W ≤ 4*n) :
    1952*c^2*n + 16384*(6*c/d)^2*V + 18*(6*c/d)*(c*(W*(3/2))) ≤
      30000000*c^2*n := by
  have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have h₁ : 16384*(6*c/d)^2 * V ≤ 16384*(6*c)^2*(36*n) := by
    apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 16384*(6*c/d)^2)).trans_eq
    field_simp
  have h₂ : 18*(6*c/d)*(c*(W*(3/2))) ≤ 18*(6*c)*(c*(4*n*(3/2))) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hw (by norm_num : (0:ℝ) ≤ 3/2)) hc.le)
      (by positivity : 0 ≤ 18*(6*c/d))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_self (by positivity) hd) (by positivity)) (by positivity))
  linarith only [h₁,h₂,mul_nonneg (sq_nonneg c) hn]

def loss (T B : ℕ) (r : ℝ) := principal 1*(Real.log T)^2 + reserve B 1*r

theorem Balanced.tilt (h : Balanced F T x I y s g n d)
    (hp : Mixed.Uniform p) (hm : MeasurePreserving opposite (ref p) (ref p))
    (ha : Direction a) (hT : 4 ≤ T) (hb : T ≤ B) (hL : 12*B ≤ L+3)
    (hc : 0 < c) (hc' : 12*c ≤ 1) (ht : 0 < t) (hu : 0 < u)
    (hg : Ground (squareBox he) ω t u ψ) :
    c * (∫ r, sample g a r ∂Bias.law (outcomes (squareBox he) ω ψ p) (action c d g a)) ≤
       F.card * loss T B (t/u) + 30000000*c^2*n := by
  have hd : 0 < d := zero_lt_one.trans_le h.side
  have h₀ : 2*(6*c/d) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (div_le_self (by positivity) h.side) (by norm_num :
      (0:ℝ) ≤ 2)).trans (by linarith)
  have hh := source_estimate he hp hm ha ht hu hg (action_cont _ _ _ _)
    (h.action_slope he ha hc) (by positivity) h₀ hc.le
    (fun _ hn hf => h.energy ha hT hb hL hc.le (by linarith) ht hu hg hn hf)
  unfold loss
  linarith only [hh,error_sum h.side h.count hc h.space h.mass]

end Signal
end Hubbard
