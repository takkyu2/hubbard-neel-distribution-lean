module

public import Hubbard.LocalLenses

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


def Mid (A : Stage) (R : Space (Site L)) (y : Site L) :=
  ∀ j, A.middle ≤ j → j < A.splitAt → A.cloud R j y

theorem Authorized.chain (h : Authorized N p R) (g : RangeFit A L) (hy : y₀ ∈ N.Z)
    (hz : Flux.Near 1 y₀ z₀) (he : R ∉ A.exception O (i₀,z₀))
    (hm : Mid A R y₀) : A.steps R A.bridge A.fine y₀ := by
  have hi := g.cal.geom
  intro j hj hk
  rcases lt_or_ge j A.middle with h₁|h₁
  · exact g.short_ok (N.in_arena hy) hz he hj h₁
  rcases lt_or_ge j A.splitAt with h₂|h₂
  · exact hm j h₁ h₂
  have h₃ := hk.trans hi.last
  obtain ⟨t,ht,hu⟩ := in_tile hi (h₃.trans hi.child.le) (N.in_arena hy)
  have ht' := sheet_book h₂ h₃ ht
  have h₄ := (in_sheet.mp ht).1
  have hn : t ∉ M₁ := fun hw =>
    (Finset.mem_sdiff.mp (N.canopy.region.safe hy)).2
      (mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨hw,h₄.le.trans hk⟩,hu⟩)
  subst j
  exact ⟨_,near_points hu,(g.cal.read (hi.first_cut.trans h₂) h₃ (h t ht' hn)).1⟩

theorem Authorized.retain {test : Flux.Probe (arena (O i₀) A.D) A.n A.D}
    (h : Authorized N p R) (g : RangeFit A L) (hf : Funded A L B₁)
    (hp : p ∈ A.F) (ht : Endpoints test) (hq : ‖p.a-q.a‖ ≤ A.h/4)
    (hy : Y ⊆ N.Z) (hm : ∀ y ∈ Y, Mid A R y) :
    Retained test q A.c R Y (affected (A.damaged O) R i₀) (affected (A.exception O) R i₀) := by
  obtain ⟨a,ha⟩ := h.light g.cal hf hp
  apply ha.retained ht hq N.in_arena hy
  · intro z hz w hw hn
    rw [mem_affected] at hn
    exact ⟨g.clear (N.in_arena (hy hz)) hw hn,
      h.chain g (hy hz) hw (fun he => hn (.inr he)) (hm _ hz)⟩
  intro z hz hn
  rw [mem_affected] at hn
  exact ⟨g.sparse (N.in_arena (hy hz)) hn,
    h.chain g (hy hz) (Flux.Near.refl _ _) hn (hm _ hz)⟩

theorem read_middle (g : Calibrated A L) (hy : y₀ ∈ arena o A.D)
    (h : ∀ t ∈ A.middleBook, y₀ ∈ tile A o t → bell A o z₀ p t R < 3/4) :
    Mid A R y₀ := by
  intro j hj hk
  have hi := g.geom
  obtain ⟨t,ht,hu⟩ := in_tile hi (hk.le.trans ((hi.fifth.trans hi.last).trans hi.child.le)) hy
  have hh := h t (sheet_book hj (Nat.le_sub_one_of_lt hk) ht) hu
  have hf := (in_sheet.mp ht).1
  subst j
  exact ⟨_,near_points hu,(g.read (hi.order.trans (hi.second.trans (hi.third.trans hj)))
    (hk.le.trans (hi.fifth.trans hi.last)) hh).1⟩

theorem mid_off (hk : A.middle < A.splitAt) (ht : sh ∈ A.middleBook)
    (hl : A.splitAt ≤ A.top) (hn : R ∉ lost A o sh) : bell A o z₀ p sh R = 0 := by
  have hh := (in_book.mp ht).2.1
  exact bell_off hn fun he => by omega

end Hubbard.Compass
