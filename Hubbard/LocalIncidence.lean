module

public import Hubbard.ScoreDecisions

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


theorem near_scope (h : u₀ ∈ scopes A O j (i₀,y₀)) :
    u₀ ∈ layer A.wide ι j ∧ u₀.1 = i₀ ∧
      Flux.Near (reach A j) y₀ (whereAt A.wide O u₀) := mem_filter.mp h

theorem scopes_reverse (A : Stage) (O : ι → Site L) (j : ℕ)
    (U : Finset (ι × Site L)) (t : ι × Label) :
    (U.filter fun z => t ∈ scopes A O j z).card ≤ (2*reach A j+1)^2 := by
  apply le_trans _ (hood_card (whereAt A.wide O t) (reach A j))
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro z hz
    exact (near_scope (mem_filter.mp hz).2).2.2.symm.cover
  intro z hz w hw he
  exact Prod.ext ((near_scope (mem_filter.mp hz).2).2.1.symm.trans
    (near_scope (mem_filter.mp hw).2).2.1) he

theorem Separate.scopes_direct (h : Separate A O) (g : RangeFit A L) (hj : j ≤ A.top)
    (z : ι × Site L) :
    (scopes A O j z).card ≤ (2*(reach A j+2^j)+1)^2 := by
  have hu : scopes A O j z ⊆ layer A.wide ι j := filter_subset ..
  have hn := (h.local_layers g hj).restrict hu
  have hx := (g.cal.geom.Ltop hj).trans g.cal.geom.width
  have ht : ∀ t ∈ scopes A O j z, Flux.Near (reach A j) z.2 (whereAt A.wide O t) :=
    fun _ ht => (mem_filter.mp ht).2.2
  exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2^j:ℕ)^2)).trans (hn.near_size hx ht)

theorem Separate.local_samples (h : Separate A O) (g : RangeFit A L)
    (hl : A.bottom ≤ j) (hj : j ≤ A.top) :
    Samples A O j (layer A.wide ι j) (whereAt A.wide O)
      (fun t => A.loss j (whereAt A.wide O t)) := by
  refine ⟨hl,hj,h.local_layers g hj,?_,fun _ _ => rfl⟩
  intro t ht
  have hw := hj.trans (g.cal.geom.child.le.trans (Nat.le_succ _))
  have hv : whereAt A.wide O t ∈ arena (O t.1) A.wide.D := by
    apply tile_inside_arena hw (in_layer.mp ht)
    have he : 0 < edge t.2 := by unfold edge;positivity
    exact in_square.mpr ⟨0,in_grid.mpr (by simpa using he),congrFun shift_zero _⟩
  exact ⟨t.1,(arena_near hv).mono (by rw [A.wide_D];omega)⟩

theorem lanes_le (A : Stage) (j : ℕ) : lanes A j ≤ 64*A.D :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem TailBudget.pool (v : TailBudget A) (ι : Type) [Fintype ι] (j : ℕ) :
    Bulk A.x (Fintype.card ι) (layer A.wide ι j).card 3 := by
  have hh := lanes_le A.wide j
  rw [Stage.wide_D,← mul_assoc] at hh
  rw [Cascade.Bulk,layer_size,Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (show (((lanes A.wide j)^2:ℕ):ℝ) ≤ (128*A.D)^2 by
    exact_mod_cast Nat.pow_le_pow_left hh 2).trans v.sites

theorem Children.lens_input (h : Children A O μ) (v : TailBudget A) (g : RangeFit A L)
    (hs : Separate A O) (hl : A.bottom ≤ j) (hj : j ≤ A.top) :
    Watch.Input (lens A O j) μ A.x (Fintype.card ι) :=
  (hs.local_samples g hl hj).input g.cal h (v.pool ι j) (scopes A O j)

theorem Geometry.reach_le (g : Geometry A L) (hl : A.bridge ≤ k) (hj : j ≤ k) :
    2*(reach A j+2^j)+1 ≤ 9*2^k := by
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hp : 0 < (2:ℕ)^k := by positivity
  have h₃ := g.span
  unfold reach
  omega

end Hubbard.Compass
