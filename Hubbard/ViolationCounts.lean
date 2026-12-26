module

public import Hubbard.GeometricMargin

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}
variable {ι : Type} {I J : Finset ι} {f g : ι → Vector} {w₀ w₁ : ι → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {q : Plane} {ℓ : ℝ}
open Weave
open LocalTurn.Tile hiding grid
open XY hiding single energy term Near grid
variable {L s D n k j l K H : ℕ} {o y₀ z₀ i : Site L} {C : ℝ} {R R' : Space (Site L)}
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

variable {A : Stage} {B₁ : Allowance} {Z G : Finset (Site L)} {v₁ : Plane}

variable {sh : ℕ × Signal.Index} {M₁ M₂ M₃ : Finset (ℕ × Signal.Index)}

open Cascade
variable [Fintype ι] {O : ι → Site L} {i₀ : ι} {u₀ : ι × Label}

variable {d₁ : Deck A B₁ O q} {z₂ : Issue A ι}

open MeasureTheory
variable {μ ν : Measure (Space (Site L))}

open Counts
variable {κ : Type} {W₁ : Finset κ} {a₁ : κ → Site L} {ev : κ → Set (Space (Site L))}


theorem one_needed (hk : 1 ≤ x) (hj : j ≤ A.rank) : 1 ≤ needed A x j :=
  one_le_mul_of_one_le_of_one_le hk
    (one_le_exp_iff.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr (logEdge_le hj))))

theorem needed_mul (A : Stage) (k : ℝ) (j : ℕ) :
    needed A k j * costAt j = targetCost A k := by
  rw [needed,costAt,targetCost,mul_assoc,powR,powR,powR,← exp_add]
  congr 2
  ring

theorem needed_line (A : Stage) (k : ℝ) (j : ℕ) :
    (2^j:ℝ) * needed A k j = k*costAt A.rank*scaled j := by
  have he := scaled_at j
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  rw [← he,mul_comm _ (needed _ _ _),← mul_assoc,needed_mul]
  rfl

def copies (A : Stage) (k : ℝ) (j : ℕ) := ⌈10*needed A k j⌉₊

theorem copies_hi (hk : 1 ≤ x) (hj : j ≤ A.rank) :
    (copies A x j:ℝ) ≤ 11*needed A x j := by
  have hv := one_needed hk hj
  have hm := Nat.ceil_lt_add_one (by linarith only [hv] : 0 ≤ 10*needed A x j)
  unfold copies
  linarith only [hm,hv]

theorem copies_lo (hk : 1 ≤ x) (hj : j ≤ A.rank) :
    x ≤ needed A x j ∧ 10*needed A x j ≤ (copies A x j:ℝ) :=
  ⟨le_mul_of_one_le_right (zero_le_one.trans hk)
    (one_le_exp_iff.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr (logEdge_le hj)))),
    Nat.le_ceil _⟩

theorem copies_mass (hk : 1 ≤ x) (hj : j ≤ A.rank) (hx : 0 ≤ A.x) :
    2*(3*A.x+targetCost A x) ≤ (copies A x j:ℝ)*costAt j := by
  have h₁ := mul_le_mul_of_nonneg_right (copies_lo hk hj).2
    (show 0 ≤ costAt j from (exp_pos _).le)
  rw [mul_assoc,needed_mul] at h₁
  have h₂ : 8/10*A.x+1 ≤ targetCost A x :=
    (add_one_le_exp _).trans (le_mul_of_one_le_left (exp_pos _).le hk)
  linarith only [h₁,h₂,hx]

theorem copies_line (hk : 1 ≤ x) (hj : j ≤ A.rank) :
    (2:ℝ)^j * ((copies A x j:ℝ) * (packing+1)) ≤ lineRate A x j := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (copies_hi hk hj)
    (by positivity : 0 ≤ (packing:ℝ)+1)) (by positivity : 0 ≤ (2:ℝ)^j)).trans ?_
  rw [show (2:ℝ)^j * (11*needed A x j * ((packing:ℝ)+1)) =
    (2^j*needed A x j)*(11*(packing+1)) by ring,needed_line,lineRate]
  exact le_of_eq (by ring)

theorem target_tilt (hx : 0 ≤ A.x) (hk : 0 ≤ x) : targetCost A x ≤ tiltCap A.x x :=
  mul_le_mul_of_nonneg_left (powR_mono hx (by norm_num)) hk

theorem tilt_bigger (hx : 0 ≤ A.x) (hk : 0 ≤ x)
    (hd : Bias.Dominated μ ν (targetCost A x)) : Bias.Dominated μ ν (tiltCap A.x x) :=
  fun V hv => (hd V hv).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (target_tilt hx hk)) measureReal_nonneg)

theorem Samples.tilted [Nonempty ι] [IsProbabilityMeasure ν]
    (hs : Samples A O j W₁ a₁ ev) (hc : Children A O μ) (g : Calibrated A L)
    (v : TailBudget A) (hj : A.bridge ≤ j) (hW : Cascade.Bulk A.x (Fintype.card ι) W₁.card 3)
    (hd : Bias.Dominated μ ν (targetCost A (Fintype.card ι))) :
    (2:ℝ)^j * ∑ t ∈ W₁, ν.real (ev t) ≤ lineRate A (Fintype.card ι) j := by
  have hk : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos (α:=ι)
  have hh := hs.high.trans g.geom.child.le
  obtain ⟨h₁,h₂⟩ := copies_lo hk hh
  have ht := hs.tail hc (show needed A (Fintype.card ι) j ≤ (copies A (Fintype.card ι) j:ℝ) by
    linarith only [h₁,h₂,hk])
  have he := tilted_count ht (hs.pack g.geom) (hs.meas g) hd le_rfl
    (le_trans hW (mul_le_mul_of_nonneg_right
      (by linarith only [h₁,h₂,hk]) (exp_pos (3*A.x)).le)) (v.rising j hj)
    (copies_mass hk hh v.volume.huge.nn)
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^j)).trans (copies_line hk hh)

end Hubbard.Compass
