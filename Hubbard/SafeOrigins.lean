module

public import Hubbard.IlluminatedMesh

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



variable {Y P E₀ : Finset (Site L)} {W₁ : Finset (Site L)}
    {test : Flux.Probe W₁ A.n A.D}

theorem right_near (P : Flux.Probe W₁ n s) (z : Site L) :
    Flux.Near 1 z (Flux.shift P.offset z) :=
  near_shift z (in_grid.mpr ⟨Nat.lt_succ_of_le P.short.1,Nat.lt_succ_of_le P.short.2⟩)

theorem Light.fine (H : Light A B₁ R p a Z G)
    (hj : j = A.n ∨ j = 2*A.n) (hq : ‖p.a-q.a‖ ≤ A.h/4)
    (ho : o ∈ Z) (hy : A.steps R A.bridge A.fine o) (hz : Flux.Near 1 o z₀)
    (h₀ : A.smallClear R z₀) (ht : Flux.Near 1 z₀ y₀) :
    Flux.fine q A.c R j y₀ := by
  have hh := H.fund.geom
  have hg := (((hh.mesh hj).1).place hh.large (s:=0) (by simp) hh.length).inside y₀
  exact (H.bright hj hq ho hy hz h₀ ht).fine H.fund.cone hg.pos hg.fits

theorem Light.retained (H : Light A B₁ R p a Z G)
    (ht : Endpoints test) (hq : ‖p.a-q.a‖ ≤ A.h/4) (hw : Z ⊆ W₁) (hy : Y ⊆ Z)
    (hu : ∀ z ∈ Y, ∀ w, Flux.Near 1 z w → w ∉ P → A.smallClear R w ∧
      A.steps R A.bridge A.fine z)
    (he : ∀ z ∈ Y, z ∉ E₀ → A.sparse R z ∧ A.steps R A.bridge A.fine z) :
    Retained test q A.c R Y P E₀ := by
  refine ⟨hy.trans hw,?_,?_,?_⟩
  · intro z hz hp
    have hx := Flux.Near.refl z 1
    obtain ⟨h₁,h₂⟩ := hu z hz z hx hp
    exact ⟨H.fine ht.1 hq (hy hz) h₂ hx h₁ hx,H.fine ht.2 hq (hy hz) h₂ hx h₁ hx⟩
  · intro z hz hp
    have hn := right_near test z
    by_cases hz' : z ∈ Y
    · obtain ⟨ha,hb⟩ := hu z hz' z (Flux.Near.refl _ _) hp
      exact H.fine ht.2 hq (hy hz') hb (Flux.Near.refl _ _) ha hn
    have hx : Flux.shift test.offset z ∈ Y := by
      by_contra hy'
      exact (mem_filter.mp hz).2.2 (iff_of_false hz' hy')
    obtain ⟨ha,hb⟩ := hu _ hx z hn.symm hp
    exact H.fine ht.2 hq (hy hx) hb hn.symm ha hn
  intro z hz ht'
  obtain ⟨h₁,h₂⟩ := he _ hz ht'
  have hf := H.admits ht.1 hq (hy hz) h₂ h₁ (Flux.Near.refl _ _)
  have hg := H.admits ht.2 hq (hy hz) h₂ h₁ (right_near test z)
  change meets test.left q (walk z.val 0) A.c R ∧ _
  rw [show walk z.val 0 = z.val from congrFun shift_zero _]
  exact ⟨hf,hg⟩


end Hubbard.Compass
