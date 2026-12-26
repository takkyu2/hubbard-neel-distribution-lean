module

public import Hubbard.ActualTariff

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


def Stage.gap (A : Stage) : ℝ := (A.n:ℝ)^70
def Stage.lump (A : Stage) : ℝ := (A.D:ℝ)/(A.n:ℝ)^405
def Stage.level (A : Stage) : ℝ := A.target.osc/(256*(palette A).card)

structure Room (A : Stage) : Prop where
  rate : Fees A
  gate : powR A.x (-1/10000) ≤ A.level
  room : exp (-A.gap/8) ≤ A.level
  key : 256*major A.n ≤ exp (A.gap/8)
  spread : (64*(A.D:ℝ))^2 ≤ exp (2*A.x+A.gap)
  bill : 129*A.lump*A.C + (64*(A.D:ℝ))^2 * exp (-(A.n:ℝ)^102) ≤
    A.D*A.level/8

theorem Geometry.pos (g : Geometry A L) : 0 < A.n := g.large.one

theorem Geometry.lump (g : Geometry A L) : A.lump ≤ A.D :=
  div_le_self (Nat.cast_nonneg _) (one_le_pow₀ g.large.real_one)

theorem lump_nn (A : Stage) : 0 ≤ A.lump := by unfold Stage.lump;positivity

theorem Ticket.surface (t : Ticket A B₁ o q) :
    (perimeter (arena o A.D) t.mask.Z east north:ℝ) ≤ A.lump := by
  have hh := t.money.bank.geom.pos
  rw [Stage.lump,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast t.money.surface t.size t.scope t.mask

theorem kept_border (r : Pick A B₁ o q) :
    ((wall (lot r) (kept r) (Flux.shift (reading r).offset)).card:ℝ) ≤ A.lump := by
  cases r with
  | none =>
    rw [wall_all (Q:=lot (none : Pick A B₁ o q))
      (Z:=kept (none : Pick A B₁ o q)) (empty_subset _),card_empty,Nat.cast_zero]
    exact lump_nn A
  | some t =>
    exact (Nat.cast_le.mpr (short_wall (retreat o (32*A.D)) (64*A.D) t.mask.Z
      t.test.short)).trans t.surface

theorem kept_gap (r : Pick A B₁ o q) :
    ((lot r \ kept r).card:ℝ) ≤ A.lump * (64*A.D) := by
  cases r with
  | none =>
    have hn := lump_nn A
    simp only [lot,kept,Option.elim,empty_sdiff,card_empty,Nat.cast_zero]
    positivity
  | some t =>
    apply le_trans _ (mul_le_mul_of_nonneg_right t.surface (by positivity : 0 ≤ 64*(A.D:ℝ)))
    exact_mod_cast t.mask.area

theorem tally_cap {Z : ι → Finset (Site L)} (h : ∀ i, ((Z i).card:ℝ) ≤ x) :
    tally Z ≤ Fintype.card ι * x := by
  simpa only [sum_const,card_univ,nsmul_eq_mul,Flux.tally] using
    sum_le_sum (s:=univ) (fun i _ => h i)

theorem domain_cap (g : Geometry A L) (d₁ : Deck A B₁ O q) :
    tally (domain d₁) ≤ Fintype.card ι * (64*(A.D:ℝ))^2 :=
  tally_cap fun i => by exact_mod_cast lot_card g (d₁ i)

theorem border_cap (d₁ : Deck A B₁ O q) :
    tally (borders (readout d₁) (island d₁)) ≤ Fintype.card ι * A.lump :=
  tally_cap fun i => kept_border (d₁ i)

theorem Room.initial (h : Room A) (g : Geometry A L) (d₁ : Deck A B₁ O q) :
    Flux.base (readout d₁) (island d₁) A.C ≤
    exp A.x * threshold A (Fintype.card ι) / 8 := by
  have hd : 0 < (A.D:ℝ) := by exact_mod_cast A.D_pos
  have he := tally_cap (Z:=fun i => domain d₁ i \ island d₁ i) fun i => kept_gap (d₁ i)
  have hz := (show tally (island d₁) ≤ tally (domain d₁) from sum_le_sum fun i _ =>
    Nat.cast_le.mpr (card_le_card (kept_lot (d₁ i)))).trans (domain_cap g d₁)
  have hc := h.rate.nonneg
  rw [Flux.base,A.exp]
  refine le_trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hc) (by positivity))
      (mul_le_mul_of_nonneg_right (border_cap d₁) hc))
      (mul_le_mul_of_nonneg_right hz (exp_pos _).le)) ?_
  have hh := mul_le_mul_of_nonneg_left h.bill (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))
  rw [show threshold A (Fintype.card ι) = Fintype.card ι*A.level from rfl]
  convert hh using 1
  · field_simp;ring
  ring

end Hubbard.Compass
