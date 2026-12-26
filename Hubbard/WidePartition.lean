module

public import Hubbard.CoarsePrescription
public import Hubbard.WatchResidual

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


theorem arena_near (h : y₀ ∈ arena o D) : Flux.Near (32*D) o y₀ :=
  in_hood.mp (show y₀ ∈ hood o (32*D) from
    (show points (retreat o (32*D)) (64*D) ⊆ points (retreat o (32*D)) (2*(32*D)+1) from
      by
        intro y hy
        obtain ⟨v,hv,rfl⟩ := in_square.mp hy
        exact in_square.mpr ⟨v,grid_mono (by omega) hv,rfl⟩) h)

def Stage.wide (A : Stage) := {A with rank := A.rank+1}

theorem Stage.wide_D (A : Stage) : A.wide.D = 2*A.D := pow_succ' ..

theorem in_wide (g : Geometry A L) (hy : y₀ ∈ arena o A.D)
    (hz : Flux.Near (1+2*side A.n) y₀ z₀) : z₀ ∈ arena o A.wide.D := by
  have he : 2^A.bridge ≤ A.D := Nat.pow_le_pow_right (by decide)
    (g.mid.trans (g.last.trans g.child.le))
  have hs := g.span
  rw [A.wide_D]
  exact in_arena (by unfold Stage.D;positivity) (((arena_near hy).add hz).mono (by omega))

theorem square_cover (hL : 64*A.D ≤ L+3)
    (hj : j ≤ A.rank) (hy : y₀ ∈ arena o A.D) :
    ∃ t ∈ sheet A j, y₀ ∈ tile A o t := by
  have ha := address_mem (by positivity : 0 < 2^j) (lanes_mul hj).ge hL
    (o:=retreat o (32*A.D)) hy
  refine ⟨(j,address (retreat o (32*A.D)) (2^j) y₀),in_sheet.mpr ⟨rfl,ha⟩,?_⟩
  exact address_cell (by positivity : 0 < 2^j) hL (o:=retreat o (32*A.D)) hy

def layer (A : Stage) (ι : Type) [Fintype ι] (j : ℕ) := (univ : Finset ι) ×ˢ sheet A j

def whereAt (A : Stage) (O : ι → Site L) (t : ι × Label) :=
  corner A (O t.1) t.2

theorem in_layer : u₀ ∈ layer A ι j ↔ u₀.2 ∈ sheet A j := by simp [layer]

theorem edge_layer (ht : u₀ ∈ layer A ι j) : edge u₀.2 = 2^j := by
  rw [edge,(in_sheet.mp (in_layer.mp ht)).1]

theorem layer_size (A : Stage) (ι : Type) [Fintype ι] (j : ℕ) :
    (layer A ι j).card = Fintype.card ι * (lanes A j)^2 := by
  rw [layer,card_product,card_univ,sheet_size]

theorem layer_sep (hL : 64*A.D ≤ L+3) (hj : j ≤ A.rank)
    (hs : Flux.Spaced univ O n) (hn : 32*A.D ≤ n) :
    Scattered (layer A ι j) (whereAt A O) (2^j) := by
  intro a ha b hb hn'
  have hL' := (lanes_mul hj).le.trans hL
  have hc (t : ι × Label) (ht : t ∈ layer A ι j) {x} (hx : x ∈ points (whereAt A O t) (2^j)) :
      x ∈ hood (O t.1) n ∧ address (retreat (O t.1) (32*A.D)) (2^j) x = t.2.2 := by
    rw [← edge_layer ht] at hx
    have hv := tile_inside_arena hj (in_layer.mp ht) (O t.1) hx
    refine ⟨((arena_near hv).mono hn).cover,?_⟩
    unfold whereAt corner at hx
    rw [edge_layer ht] at hx
    exact tile_address (in_sheet.mp (in_layer.mp ht)).2 hL' hx
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨h₁,h₂⟩ := hc a ha hx
  obtain ⟨h₃,h₄⟩ := hc b hb hy
  have he : a.1 = b.1 := by
    by_contra h
    exact disjoint_left.mp (hs (mem_univ _) (mem_univ _) h) h₁ h₃
  rw [he] at h₂
  exact hn' (Prod.ext he (Prod.ext (((in_sheet.mp (in_layer.mp ha)).1).trans
    (in_sheet.mp (in_layer.mp hb)).1.symm) (h₂.symm.trans h₄)))

end Hubbard.Compass
