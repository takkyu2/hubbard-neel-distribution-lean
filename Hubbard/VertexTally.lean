module

public import Hubbard.ArrayPacking

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}
variable {ι : Type} {I J : Finset ι} {f g : ι → Vector} {w₀ w₁ : ι → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {q : Plane} {ℓ : ℝ}
open Weave LocalTurn.Tile
open XY hiding single energy term Near grid
variable {L s D n k j l K H : ℕ} {o y₀ z₀ i : Site L} {C A : ℝ} {R R' : Space (Site L)}
open Signal
variable {F : Site L → E} {t₀ : Signal.Index}

variable {B J₀ : Finset (Site L)} {ρ ζ α β ξ : ℝ}

variable {F₀ : Finset Plane} {D₀ : ℕ}

open Flux

variable {T U V : Rule} {he : Even (L+3)}

variable {W : Rule} {z₁ : Site L}

variable {S : ℕ → Rule} {φ : ℕ → ℝ} {j₀ j₁ j₂ : ℕ}

variable {M₀ : Mesh} {X : Type} {W₀ : Finset X} {g₀ : X → Site L}
  {P₀ : Site L → Prop} {d₀ : ℕ}



theorem crowd_mass {u N : ℕ} (hs : 0 ≤ y) (hy : y^5 = (u:ℝ)^4)
    (hn : y*N ≤ x) :
    ((N:ℝ)*(25*u^2))^2 ≤ 625*x^5 := by
  have hv : (N:ℝ)^2 ≤ (N:ℝ)^5 := by
    rcases N.eq_zero_or_pos with he|he
    · simp [he]
    exact pow_le_pow_right₀ (by exact_mod_cast he : (1:ℝ) ≤ N) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hs (Nat.cast_nonneg _)) hn 5)
    (by norm_num : (0:ℝ) ≤ 625))
  rw [mul_pow _ (N:ℝ),hy]
  linarith only [mul_le_mul_of_nonneg_left hv (pow_nonneg (Nat.cast_nonneg (α:=ℝ) u) 4)]

def TightLog (n : ℕ) (x : ℝ) := (n:ℝ)^100 ≤ x ∧ x ≤ 2^101*(n:ℝ)^100

def packing : ℕ := priceFactor (2*1024)

theorem crowd_volume (h : Large n) (ht : TightLog n x) :
    625*(40*x*packing)^5 ≤ ((n:ℝ)^252)^2 := by
  have ha : 0 ≤ x := (by positivity : 0 ≤ (n:ℝ)^100).trans ht.1
  have hb : 0 ≤ (packing:ℝ) := by positivity
  have hx : 625*(40*2^101*(packing:ℝ))^5 ≤ (n:ℝ)^4 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity)
      (show (2:ℝ)^200 ≤ n by exact_mod_cast h) 4)
    norm_num [packing,priceFactor]
  have hz := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ) ≤ 40)) hb
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz 5)
    (by norm_num : (0:ℝ) ≤ 625)).trans
  exact le_trans (le_of_eq (by ring) :
    _ ≤ 625*(40*2^101*(packing:ℝ))^5 * (n:ℝ)^500)
    ((mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (n:ℝ)^500)).trans_eq (by ring))



theorem rpow_fifth (y : ℝ) : (Cascade.powR y (8/10))^5 = (exp y)^4 := by
  rw [Cascade.powR,← exp_nat_mul,← exp_nat_mul]
  congr 1
  push_cast
  ring

theorem crowd_area {u N : ℕ} (h : Large n) (ht : TightLog n x)
    (hy : exp y = u) (hn : Cascade.powR y (8/10)*N ≤ 40*x*packing) :
    N*(25*u^2) ≤ n^252 := by
  have hf := rpow_fifth y
  rw [hy] at hf
  have he := (crowd_mass (exp_pos _).le hf hn).trans (crowd_volume h ht)
  exact_mod_cast le_of_sq_le_sq he (by positivity)

theorem array_count (h : Large n) (hj : n ≤ j) {u : ℕ}
    (hu : u*(j^98)^2 ≤ n^252) : u ≤ n^56 := by
  have hh := h.one
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n^98)^2)
  refine le_trans ?_ (show n^252 ≤ n^56*(n^98)^2 by ring_nf;exact le_rfl)
  exact (Nat.mul_le_mul_left u (Nat.pow_le_pow_left (Nat.pow_le_pow_left hj 98) 2)).trans hu



/-- Nearby failures need not be from disjoint levels. Their price
is paid separately at each level below the common bridge width. -/
def Hidden (x : ℝ) (s : ℕ) (P : Site L → Prop) :=
  ∃ U : Finset (Site L),
    Cascade.powR (log (s:ℝ)) (8/10)*U.card ≤ 40*x*packing ∧
    ∀ y, ¬P y → ∃ z ∈ U, y ∈ points z s

theorem Hidden.array (hv : Hidden x s P₀) (h : Large n) (ht : TightLog n x) (hj : n ≤ j)
    (hs : j^98 ≤ s) (hl : (model j).width ≤ L+3) (o : Site L) :
    (univ.filter (fun u => ¬P₀ ((model j).loc o u))).card ≤ n^56 := by
  have hn := h.one.trans hj
  have hp : 0 < j^98 := by positivity
  have hy := hp.trans_le hs
  obtain ⟨U,hU,hV⟩ := hv
  exact array_count h hj ((vertex_union (P₀:=P₀) o hp hl hs U id
    (fun u hu => hV _ hu)).trans (crowd_area h ht (exp_log (by positivity)) hU))


end Hubbard.Compass
