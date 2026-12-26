module

public import Hubbard.Families

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Cube
open Circuit Flip
variable {m : ℕ} {I : Type} [Fintype I]

namespace Choice
def radius (H : ℕ) : ℝ := 1 / (320*(H+1))
def width (H n : ℕ) : ℝ := radius H / (2*(n+1))
def step (H n : ℕ) (B : ℝ) : ℝ := width H n / (2*B)

variable {H n M b j : ℕ} {B t : ℝ}

theorem pos (H : ℕ) : 0 < radius H := by unfold radius; positivity

theorem small (H : ℕ) : radius H ≤ 1 := by
  unfold radius
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) H]

theorem width_pos (H n : ℕ) : 0 < width H n := by
  have hh := pos H
  unfold width
  positivity

theorem width_le (H n : ℕ) : width H n ≤ 1 :=
  (div_le_self (pos H).le (by linarith [Nat.cast_nonneg (α:=ℝ) n] :
    (1:ℝ) ≤ 2*(n+1))).trans (small H)

theorem step_pos (H n : ℕ) (hb : 0 < B) : 0 < step H n B :=
  div_pos (width_pos ..) (by positivity)

theorem step_lt (H n : ℕ) (hb : 1 ≤ B) : step H n B < width H n :=
  div_lt_self (width_pos ..) (by linarith)

theorem ratio (H n : ℕ) (B : ℝ) : 2*step H n B/width H n = B⁻¹ := by
  have hw := (width_pos H n).ne'
  simp only [step,div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem rate (ht : 0 < t) (ht' : t ≤ 1) : Support.rate t 1 ≤ 40 := by
  rw [Support.rate,abs_of_pos ht,abs_one]
  linarith

theorem range (H n : ℕ) : (n:ℝ)*width H n < radius H := by
  rw [width,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith [pos H]

theorem mesh (H n : ℕ) (ht : 0 < t) (ht' : t ≤ 1) (hb : 1 ≤ B) :
    MeshBounds t 1 (step H n B) (radius H) (width H n) H n := by
  refine ⟨zero_lt_one,pos H,?_,?_,step_pos _ _ (by linarith),step_lt _ _ hb,range ..⟩
  · have hp := pos H
    apply (mul_le_mul_of_nonneg_left (rate ht ht') (show (0:ℝ) ≤ 4*H*radius H by positivity)).trans
    rw [radius]
    field_simp
    linarith
  · rw [abs_one,radius]
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) H]

theorem duration (H n : ℕ) (hb : 0 < B) :
    ((H*n:ℕ):ℝ)*step H n B ≤ 1/(1280*B) := by
  rw [Nat.cast_mul,step,width,radius]
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) H,Nat.cast_nonneg (α:=ℝ) n]

theorem action (H n : ℕ) (ht : 0 < t) (ht' : t ≤ 1) (hb : 2*(M+1:ℝ) ≤ B) :
    ((2*(H*n)+H*n:ℕ):ℝ)*|step H n B| * (8*(Support.rate t 1*(M+1))) ≤ 1/2 := by
  have hp : 0 < B := (by positivity : (0:ℝ) < 2*(M+1)).trans_le hb
  have hk := Support.rate_nonneg t 1
  have ht₁ := step_pos H n hp
  rw [abs_of_pos ht₁,show 2*(H*n)+H*n = 3*(H*n) by ring,Nat.cast_mul,Nat.cast_ofNat,mul_assoc 3]
  calc
    _ ≤ 3*(1/(1280*B))*(8*(40*((M:ℝ)+1))) := by
      have hd := duration H n hp
      have hu := rate ht ht'
      gcongr
    _ ≤ _ := by field_simp; linarith [Nat.cast_nonneg (α:=ℝ) M]

variable {h W η : ℝ}

theorem valid (H n : ℕ) (ht : 0 < t) (ht' : t ≤ 1) (hb : 2*(M+1:ℝ) ≤ B)
    (hh : 0 ≤ h) (hw : 0 ≤ W) (hη : 0 ≤ η)
    (hsmall : 6*(h*W*b)*(M+1)*(((2*j+1:ℕ)^2:ℕ):ℝ) ≤ 1) :
    Cell t 1 (step H n B) h W η (H*n) M b j := by
  have hp : 0 < B := (by positivity : (0:ℝ) < 2*(M+1)).trans_le hb
  refine ⟨zero_lt_one,(step_pos _ _ hp).le,hw,hh,hη,action H n ht ht' hb,?_,?_⟩
  · unfold toll
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : (1:ℝ) ≤ (((2*j+1:ℕ)^2:ℕ):ℝ) := by exact_mod_cast (one_le_pow₀ (by omega) : (1:ℕ) ≤ (2*j+1)^2)
    refine le_trans ?_ hsmall
    calc
      _ ≤ 2*(h*W*b)*3*(M+1) := by gcongr
      _ = 6*(h*W*b)*(M+1) := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h2
  · unfold slope
    apply le_trans _ hsmall
    rw [show (M:ℝ)*((((2*j+1:ℕ)^2:ℕ):ℝ)*b*(2*h*W)) =
      2*(h*W*b)*M*(((2*j+1:ℕ)^2:ℕ):ℝ) by ring]
    gcongr <;> linarith

def fee (M b : ℕ) (W : ℝ) := 2 + 36*W^2*b*(M+1)

theorem base (N : ℕ) (hh : 0 ≤ h) (hw : 0 ≤ W)
    (hη : η ≤ h) (hs : 4*W ≤ h*8^j) :
    baseCost N j M (2*h*W) (h*W*b) (h*η) ≤ N*h^2*fee M b W := by
  have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h2 : 2/(8:ℝ)^j*(2*h*W) ≤ h^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring : 2*(2*h*W) = h*(4*W)))
      ((mul_le_mul_of_nonneg_left hs hh).trans_eq (by ring))
  have ht : toll M (h*W*b) ≤ 2*(h*W*b)*3*(M+1) := by unfold toll; gcongr
  unfold baseCost fee
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hη hh) h2)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3))
      (by positivity : 0 ≤ 2*h*W))) (Nat.cast_nonneg N)).trans_eq
  ring

def price (H n : ℕ) (A t B : ℝ) := A*overhead H n t (step H n B)
def loss (H n : ℕ) (A t B : ℝ) := A*remainder H n t (radius H) (width H n) (step H n B)

theorem price_nonneg (H n : ℕ) {A : ℝ} (ha : 0 ≤ A) (ht : 0 < t) (hb : 0 < B) :
    0 ≤ price H n A t B := by
  have hs := step_pos H n hb
  unfold price overhead
  positivity

theorem loss_nonneg (H n : ℕ) {A : ℝ} (ha : 0 ≤ A) (ht : 0 < t) (hb : 0 < B) :
    0 ≤ loss H n A t B := by
  have hs := step_pos H n hb
  have hr := pos H
  have hw := width_pos H n
  unfold loss remainder
  positivity

end Choice
end Cube
end Record
end Hubbard.Electron
