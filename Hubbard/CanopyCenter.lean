module

public import Hubbard.TowerEndpoint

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

variable {Y₁ : Type} {rank : ι → ℕ} {q₁ : Site L → Y₁} {D₂ : ι → Finset (Site L)}
    {A₀ B₀ Z : Finset (Site L)} {b₀ n₀ : ℕ}



/-- Two simultaneous consequences of the prescription. Only the
second one requires avoiding the upper list of failed cells. -/
structure Lit (S : ℕ → Rule) (p : Plane) (C : ℝ) (R : Space (Site L))
    (Z G : Finset (Site L)) (k l : ℕ) (h : ℝ) (a : Vector) (b : ℝ) : Prop where
  origin : ‖a‖ ≤ h/16
  spread : ∀ y ∈ Z, Here p h a b (pin S p C R k y)
  center : ∀ y ∈ G, ‖(pin S p C R l y).value-a‖ ≤ b

def centerCost (b₀ n₀ : ℕ) (ε : ℝ) := patchCost b₀ n₀ ε+ε

theorem Canopy.light (H : Canopy A₀ B₀ Z J D₂ rank q₁ o k l b₀ n₀)
    (hb : TopBand L S φ h α ε j₀ k l) (hp : p ∈ F₀)
    (g : Clear A₀ B₀ J D₂ rank k l S F₀ C h R)
    (hz : ‖point R (2^l) o-p.a‖ ≤ h/64) (ha : (S l).tol ≤ h/32)
    (hd : centerCost b₀ n₀ ε ≤ d) (he : d ≤ h/16) :
    Lit S p C R Z (Z \ J.biUnion D₂) k l h (pin S p C R l o).value d := by
  have hl := H.ordered
  have ht := hb.band.sound l (hb.low.trans hl) le_rfl
  have hε := ht.fee.trans (hb.swift _ hl le_rfl)
  obtain ⟨hv,h₀⟩ := (g.clean H.root _ hl le_rfl).start ht hp hz ha
  unfold centerCost at hd
  refine ⟨hv,?_,?_⟩
  · intro y hy
    exact ((H.network hb hp g hy).forth _ hv _ (by linarith) h₀).more (by linarith)
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  have hg := g.clean (o:=y) (mem_sdiff.mpr ⟨H.region.safe hy,hn⟩)
  have h₁ := (H.network hb hp g hy).trans (hb.band.climb hp hb.low le_rfl hl hg)
  have h₂ := hb.cheap _ hl le_rfl
  exact (h₁.forth _ hv _ (by linarith only [hd,he,h₂]) h₀).2.trans
    (by linarith only [hd,h₂])



variable {G₀ : Finset (Site L)}

theorem Lit.anchor (H : Lit S p C R Z G₀ k l h a d)
    (hb : Band L S φ h α j₀ l) (hp : p ∈ F₀)
    (hj : j₀ ≤ j) (hn : j ≤ n) (hk : n ≤ k) (hl : k ≤ l)
    (ho : o ∈ Z) (hg : Tower S F₀ C h R n k o)
    (hf : Tower S F₀ C h R j n y₀) (hy : Flux.Near (2*2^n) o y₀)
    (hc : d+fee (S n)+(φ k-φ j₀)+reserve α (S k) ≤ b) (he : b ≤ h/16) :
    Reach S p C R y₀ j h a b :=
  hb.finish hp hj hn hk hl hg hf hy H.origin (H.spread _ ho) hc he

theorem Reach.view (H : Reach S p C R o j h a b) (hc : 2*c ≤ (S j).base)
    (hp : ‖p.a-q.a‖ ≤ η) (hh : h/2+η ≤ σ) :
    Seen q c σ (sample R (2^j) o) :=
  ⟨hc.trans H.long,(two_norm H.near hp).trans hh⟩


end Hubbard.Compass
