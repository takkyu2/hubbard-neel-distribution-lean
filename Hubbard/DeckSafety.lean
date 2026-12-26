module

public import Hubbard.DeckDecisions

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


theorem no_points {Q P E : Finset (Site L)} {T₁ : Flux.Probe Q n D}
    (hy : Y = ∅) : Retained T₁ p c R Y P E := by
  subst Y
  exact ⟨empty_subset _,by simp,by simp [wall],by simp⟩

omit [DecidableEq ι] in
theorem pick_safe (g : RangeFit A L) (hf : Funded A L B₁) (r : Pick A B₁ (O i₀) q)
    (hy : Y ⊆ kept r)
    (hh : ∀ y ∈ Y, ∀ t ∈ A.highBook, penalty r t R < 3/4)
    (hm : ∀ y ∈ Y, ∀ t ∈ A.middleBook, y ∈ tile A (O i₀) t → penalty r t R < 3/4) :
    Retained (reading r) q A.c R Y (affected (A.damaged O) R i₀)
      (affected (A.exception O) R i₀) := by
  rcases Y.eq_empty_or_nonempty with he|⟨y,hz⟩
  · exact no_points he
  cases r with
  | none => exact (notMem_empty _ (hy hz)).elim
  | some u =>
    have ha : Authorized u.mask u.axis R := by
      intro t ht hn
      rw [← penalty_live (u:=u) hn]
      exact hh y hz t ht
    apply ha.retain g hf u.mem (catalog_end u.offered) u.close hy
    intro z ht
    apply read_middle (z₀:=u.mask.root) (p:=u.axis) g.cal (u.mask.in_arena (hy ht))
    intro t hw hu
    have hs := (in_book.mp hw).2.1
    have hn : t ∉ u.M := by
      intro h
      have hx := (in_book.mp (u.scope h)).1
      have := g.cal.geom.cut_pos
      omega
    rw [← penalty_live (u:=u) hn]
    exact hm z ht t hw hu

theorem deck_safe (g : RangeFit A L) (hf : Funded A L B₁)
    (h : noticed (owned A i₀) (charge d₁) π₀ R) :
    Retained (readout d₁ i₀) q A.c R (survive (island d₁ i₀) (barrier A O i₀) univ π₀)
      (affected (A.damaged O) R i₀) (affected (A.exception O) R i₀) :=
  pick_safe g hf (d₁ i₀) sdiff_subset
    (fun _ hy _ ht => no_high hf.geom h hy ht)
    (fun _ hy _ ht => no_middle hf.geom h hy ht)

theorem deck_coarse (h : ∀ i, quiet (d₁ i) R) :
    Cascade.coarse (intermediate A ι) (charge d₁) R = 0 :=
  sum_eq_zero fun _ hz => h _ _ (outside_intermediate.mp hz)

omit [DecidableEq ι] in
theorem deck_test :
    aggregate (readout d₁) q A.C A.x R =
    (∑ i, signalAt (d₁ i) R) / A.D := by
  have he : 0 < (A.D:ℝ) := by exact_mod_cast A.D_pos
  rw [aggregate,Stage.x,exp_log he]
  rfl

end Hubbard.Compass
