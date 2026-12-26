module

public import Hubbard.InductionStage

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



/-- The output of the prescribed coarse successes, uniform in all
choices of the surviving mesh origins. -/
structure Light (A : Stage) (B₁ : Allowance) (R : Space (Site L)) (p : Plane)
    (a : Vector) (Z G : Finset (Site L)) : Prop where
  fund : Funded A L B₁
  axis : p ∈ A.F
  lit : Lit A.child p A.C R Z G A.fine A.top A.radius a B₁.d

theorem Light.touch (H : Light A B₁ R p a Z G)
    (hj : A.bottom ≤ j) (hk : j ≤ A.primary)
    (ho : o ∈ Z) (hy : A.steps R A.bridge A.fine o)
    (hw : A.steps R j A.bridge y₀) (hn : Flux.Near (1+2*side A.n) o y₀) :
    Reach A.child p A.C R y₀ j A.radius a B₁.β := by
  have hu := H.fund
  exact H.lit.anchor hu.band.band H.axis hj (hk.trans hu.geom.second) hu.geom.mid
    hu.geom.last ho hy hw (hn.mono hu.geom.span) hu.cost hu.budget



theorem Light.visible (H : Light A B₁ R p a Z G)
    (hj : A.bottom ≤ k) (hk : k ≤ A.primary) (hs : j^98 = 2^k)
    (hq : ‖p.a-q.a‖ ≤ A.h/4)
    (ho : o ∈ Z) (hy : A.steps R A.bridge A.fine o)
    (hz : Flux.Near 1 o z₀) (hw : A.steps R k A.bridge y₀)
    (hn : Flux.Near (2*side A.n) z₀ y₀) :
    Seen q A.c A.h (sample R (j^98) y₀) := by
  rw [hs]
  exact (H.touch hj hk ho hy hw (hz.add hn)).view (H.fund.visible k hj hk)
    hq (by rw [Stage.radius];linarith only [H.fund.positive])

theorem Light.bright (H : Light A B₁ R p a Z G)
    (hj : j = A.n ∨ j = 2*A.n) (hq : ‖p.a-q.a‖ ≤ A.h/4)
    (ho : o ∈ Z) (hy : A.steps R A.bridge A.fine o) (hz : Flux.Near 1 o z₀)
    (h₀ : A.smallClear R z₀) (ht : Flux.Near 1 z₀ y₀) :
    Bright q A.c A.h R j y₀ := by
  obtain ⟨hj,_,hb,hk,hs⟩ := H.fund.geom.mesh hj
  exact OpenAt.bright h₀ H.fund.geom.large hj hb ht
    (fun _ hn hw => H.visible hb hk hs hq ho hy hz hw hn)



theorem Light.admits (H : Light A B₁ R p a Z G)
    (hj : j = A.n ∨ j = 2*A.n) (hq : ‖p.a-q.a‖ ≤ A.h/4)
    (ho : o ∈ Z) (hy : A.steps R A.bridge A.fine o)
    (h₀ : A.sparse R o) (ht : Flux.Near 1 o y₀) :
    Weave.meets j q y₀ A.c R := by
  have hg := H.fund.geom
  obtain ⟨hj,_,hb,hk,hs⟩ := hg.mesh hj
  exact Few.meets h₀ hg.large hg.log hj hg.length hb hs hg.many ht H.fund.cone
    (fun _ hn hw => H.visible hb hk hs hq ho hy (Flux.Near.refl _ _) hw hn)

theorem Light.sampled (H : Light A B₁ R p a Z G) (ho : o ∈ Z)
    (hy : A.steps R A.bridge A.fine o) (h₀ : A.smallClear R o) :
    Reach A.child p A.C R o A.primary A.radius a B₁.β := by
  have hi := H.fund.geom.order
  exact H.touch hi le_rfl ho hy
    (fun i hj hk => h₀ _ (Flux.Near.refl _ _) i (hi.trans hj) hk) (Flux.Near.refl _ _)

theorem Light.read (H : Light A B₁ R p a Z G)
    (hq : ‖p.a-q.a‖ ≤ A.h/4) (ho : o ∈ Z)
    (hy : A.steps R A.bridge A.fine o) (h₀ : A.smallClear R o) :
    ‖pixel q A.C R (2*A.n) o-lift q (point R ((2*A.n)^98) o)‖ ≤ B₁.η := by
  have hx := H.bright (.inr rfl) hq ho hy (Flux.Near.refl _ _) h₀ (Flux.Near.refl _ _)
  exact (hx.pixel_lift H.fund.cone H.fund.clip H.fund.model
    (meshAt_between A.n true) H.fund.geom.length).trans H.fund.resolution


end Hubbard.Compass
