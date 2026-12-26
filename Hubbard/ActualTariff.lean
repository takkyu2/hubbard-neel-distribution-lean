module

public import Hubbard.BarrierPrice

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

variable {N : Mask A B₁ (O i₀) M₁} {Y : Finset (Site L)}

variable [DecidableEq ι]

variable {d₁ : Deck A B₁ O q} {z₂ : Issue A ι} {π₀ : Config (Issue A ι)}


theorem lot_wall (r : Pick A B₁ o q) (s : ℕ) (z : Site L) :
    (wall (lot r) (points z s) (Flux.shift (reading r).offset)).card ≤ 4*s := by
  cases r with
  | none => exact le_trans (card_filter_le ..) (Nat.zero_le _)
  | some t =>
    exact (short_wall (retreat o (32*A.D)) _ _ t.test.short).trans (square_perimeter ..)

theorem cut_bound {Q U : Finset (Site L)} {τ : Site L → Site L}
    (hd : 0 < D) (hs : 0 ≤ x) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (ha : (U.card:ℝ) ≤ 4096*(D:ℝ)*x)
    (hw : ((wall Q U τ).card:ℝ) ≤ 4*x) (hb : 10000*(C+M) ≤ b) :
    cutPrice Q U τ (1/D) C M ≤ b*x := by
  rw [cutPrice]
  have hn : 0 < (D:ℝ) := by exact_mod_cast hd
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity :
      0 ≤ 2*(1/(D:ℝ)))) hc)
    (mul_le_mul_of_nonneg_right hw (add_nonneg hc hm))) ?_
  rw [show 2*(1/(D:ℝ))*(4096*D*x) = 8192*x by field_simp;ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hs)
  nlinarith only [mul_nonneg hc hs,mul_nonneg hm hs]

structure Fees (A : Stage) : Prop where
  nonneg : 0 ≤ A.C
  rate : 10000 * (A.C + major A.n) ≤ powR A.x (1/1000)

omit [Fintype ι] [DecidableEq ι] in
theorem Fees.amount (h : Fees A) (g : Geometry A L) (d₁ : Deck A B₁ O q)
    (z : Issue A ι) :
    cutPrice (domain d₁ z.1) (zone A (O z.1) z.2.val) (Flux.shift (readout d₁ z.1).offset)
      (1/A.D) A.C (major A.n) ≤ tariff A z := by
  have hc := h.nonneg
  have hm : 0 ≤ major A.n := (exp_pos _).le
  have hl : edge z.2.val ≤ A.D := g.Ltop (mem_Icc.mp (band_in z)).2
  unfold zone tariff
  split
  · refine cut_bound A.D_pos (by positivity) hc hm ?_ ?_ h.rate
    · rw [tile,nodes_card _ (hl.trans g.width),Nat.cast_pow,sq]
      have hx : (edge z.2.val:ℝ) ≤ A.D := by exact_mod_cast hl
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) A.D]) (by positivity)
    exact_mod_cast lot_wall (d₁ z.1) (edge z.2.val) (corner A (O z.1) z.2.val)
  refine cut_bound A.D_pos (by positivity) hc hm ?_ ?_ h.rate
  · rw [arena,nodes_card _ g.size,Nat.cast_pow,Nat.cast_mul]
    push_cast
    exact le_of_eq (by ring)
  rw [wall_all (Q:=domain d₁ z.1) (lot_in (d₁ z.1))]
  simp

theorem Fees.full (h : Fees A) (g : Geometry A L) (r : Pick A B₁ o q) :
    fullFee (lot r) A.D A.n A.C ≤ powR A.x 3 := by
  have hc := h.nonneg
  have hm : 0 ≤ major A.n := (exp_pos _).le
  have hp : 1 ≤ (A.D:ℝ) := by exact_mod_cast A.D_pos
  have hr : ((lot r).card:ℝ) ≤ (64*(A.D:ℝ))^2 := by exact_mod_cast lot_card g r
  have hx : 0 ≤ A.x := log_nonneg hp
  have hk : powR A.x (1/1000) ≤ A.D :=
    (exp_le_exp.mpr (by linarith only [hx] : 1/1000*A.x ≤ A.x)).trans_eq A.exp
  have he : powR A.x 3 = (A.D:ℝ)^3 := by
    rw [powR,← A.exp,← exp_nat_mul];norm_num
  rw [fullFee,he]
  refine le_trans (add_le_add
    (mul_le_mul (one_div_le_one_div_of_le one_pos hp |>.trans_eq (one_div_one))
      (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 2*A.C)) (by positivity)
      zero_le_one)
    (mul_le_mul_of_nonneg_right hr hm)) ?_
  linarith only [mul_le_mul_of_nonneg_right (h.rate.trans hk) (sq_nonneg (A.D:ℝ)),
    mul_nonneg hc (sq_nonneg (A.D:ℝ)),mul_nonneg hm (sq_nonneg (A.D:ℝ))]

theorem Fees.priced (h : Fees A) (g : Geometry A L) (d₁ : Deck A B₁ O q) :
    Priced (readout d₁) (barrier A O) A.C A.x (owned A) (tariff A) := by
  constructor
  · intro z
    rw [sum_eq_single_of_mem z.1 (mem_univ _),barrier_eq]
    · exact h.amount g d₁ z
    intro i _ hi
    rw [barrier_else hi,cut_zero]
  intro z
  rw [sum_eq_single_of_mem z.1 (mem_univ _),ite_eq_left (in_owned.mpr rfl)]
  · exact h.full g (d₁ z.1)
  intro i _ hi
  exact ite_eq_right (fun he => hi (in_owned.mp he).symm)

end Hubbard.Compass
