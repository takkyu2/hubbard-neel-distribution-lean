module

public import Hubbard.ExactCoverage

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


/-- Length tests on a set of failed middle and upper tiles. -/
structure Frugal (A : Stage) (M : Finset Label) : Prop where
  total : A.n^24 * bill M ≤ A.D
  below : A.n^540 * bill (lowList A M) ≤ A.D

def Favorable (A : Stage) (O : ι → Site L) (i₀ : ι) (R : Space (Site L)) :=
  Frugal A (flawed A (O i₀) R) ∧ A.n^6 * (damage A O i₀ R).card ≤ A.D^2

structure Budget (A : Stage) (B₁ : Allowance) (L : ℕ) : Prop where
  bank : MapBudget A B₁ L
  passes : A.fine = A.top ∨ A.n^385 ≤ B₁.rounds
  space : 1 ≤ (A.n:ℝ)^5 * B₁.η

theorem bill_mono (h : M₁ ⊆ M₂) : bill M₁ ≤ bill M₂ :=
  sum_le_sum_of_subset h

theorem Frugal.down (h : Frugal A M₂) (hu : M₁ ⊆ M₂) : Frugal A M₁ :=
  ⟨(Nat.mul_le_mul_left _ (bill_mono hu)).trans h.total,
    (Nat.mul_le_mul_left _ (bill_mono (filter_subset_filter _ hu))).trans h.below⟩

theorem Stage.D_pos (A : Stage) : 0 < A.D := by unfold D;positivity

theorem Frugal.cheap (h : Frugal A M₁) (hn : 1 ≤ A.n) (hu : M₁ ⊆ A.highBook) :
    Cheap A M₁ := by
  have hv := (Nat.le_mul_of_pos_left (bill M₁) (one_le_pow₀ hn : 1 ≤ A.n^24)).trans h.total
  exact ⟨hu,hv.trans_lt (by have := A.D_pos;omega)⟩

theorem gain_pow {a b c N : ℕ} (hn : 200 ≤ n) (h : a < b)
    (h₁ : n^b*c ≤ N) : 100*(n^a*c) ≤ N := by
  have he := Nat.pow_le_pow_right (show 0 < n by omega) (show a+1 ≤ b from h)
  rw [pow_succ'] at he
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ ((by decide : 100 ≤ 200).trans hn)).trans he)).trans h₁

theorem Budget.high (g : Budget A B₁ L) (hf : Frugal A M₁)
    (hu : M₁ ⊆ A.highBook) :
    100 * (A.n^405 * bill (highList A M₁)) ≤ B₁.rounds * A.D := by
  rcases g.passes with he|he
  · have hz : highList A M₁ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨hm,ht⟩ := mem_filter.mp ht
      exact ht.not_ge ((in_book.mp (hu hm)).2.1.trans he.ge)
    simp [hz,bill]
  have ht := gain_pow (a:=20) g.bank.geom.large.hundred (by decide : 20 < 24)
    ((Nat.mul_le_mul_left _ (bill_mono (show highList A M₁ ⊆ M₁ from filter_subset ..))).trans
      hf.total)
  refine le_trans ?_ (Nat.mul_le_mul he ht)
  exact le_of_eq (by ring)

theorem Budget.surface (g : Budget A B₁ L) (hf : Frugal A M₁)
    (hu : M₁ ⊆ A.highBook) (N : Mask A B₁ o M₁) :
    A.n^405 * perimeter (arena o A.D) N.Z east north ≤ A.D := by
  have ha := g.high hf hu
  have hb := Nat.mul_le_mul_left B₁.rounds (gain_pow g.bank.geom.large.hundred
    (by decide : 405 < 540) hf.below)
  have hc := Nat.mul_le_mul_left (A.n^405) N.cost
  apply le_of_mul_le_mul_left _ g.bank.pos
  linarith only [ha,hb,hc,Nat.zero_le (B₁.rounds*A.D)]

theorem Budget.area (g : Budget A B₁ L) (hf : Frugal A M₁)
    (hu : M₁ ⊆ A.highBook) (N : Mask A B₁ o M₁) :
    100 * (A.n^5 * (arena o A.D \ N.Z).card) ≤ A.D^2 := by
  have hh := g.surface hf hu N
  have hx := gain_pow g.bank.geom.large.hundred (by decide : 6 < 405) hh
  have hy := Nat.mul_le_mul_left 100 (gain_pow g.bank.geom.large.hundred
    (by decide : 5 < 6) (le_refl (A.n^6 * perimeter (arena o A.D) N.Z east north)))
  have h₁ := hy.trans hx
  have h₂ := Nat.mul_le_mul_left (100*A.n^5) N.area
  linarith only [h₂,Nat.mul_le_mul_right A.D h₁,Nat.zero_le (A.D^2)]

theorem Budget.dense (g : Budget A B₁ L) (hr : RangeFit A L) (h : Favorable A O i₀ R)
    (N : Mask A B₁ (O i₀) (upper A (flawed A (O i₀) R))) :
    DenseSet A B₁ R (O i₀) N.Z N.core (usable A O i₀ N R) := by
  have hg := g.bank.geom
  have hh := hg.large.hundred
  have h₁ := g.area (h.1.down inter_subset_left) inter_subset_right N
  have h₂ := Nat.mul_le_mul (gain_pow hh (by decide : 5 < 24) h.1.total)
    (show 2^A.top ≤ A.D from Nat.pow_le_pow_right (by decide) hg.child.le)
  have h₃ := gain_pow hh (by decide : 5 < 6) h.2
  have hx : A.n^5*((arena (O i₀) A.D \ N.Z).card +
      (bill (flawed A (O i₀) R)*2^A.top + (damage A O i₀ R).card)) ≤ A.D^2 := by
    linarith only [h₁,h₂,h₃,Nat.zero_le (A.D^2)]
  apply usable_dense hr inter_subset_left
  have hp : 0 < A.n := hg.large.one
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (A.n:ℝ)^5)
  rw [← mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) g.space)
  exact_mod_cast hx

end Hubbard.Compass
