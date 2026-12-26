module

public import Hubbard.CommonPlane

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


theorem halo_near (h : y₀ ∈ Halo.box o s) : Flux.Near s o y₀ := by
  obtain ⟨⟨a,b⟩,ha,hb,rfl⟩ := Halo.mem.mp h
  simp only at ha hb
  refine ⟨(a.toNat,b.toNat),in_grid.mpr (by dsimp;omega),
    ((-a).toNat,(-b).toNat),in_grid.mpr (by dsimp;omega),?_⟩
  have hh (v : ℤ) : (v.toNat : Coord L) = v + ((-v).toNat : Coord L) := by
    simpa only [Int.cast_add,Int.cast_natCast] using
      congrArg (fun i : ℤ => (i : Coord L)) (show (v.toNat:ℤ) = v+((-v).toNat:ℤ) by omega)
  apply Prod.ext <;> simp only [walk,LocalTurn.Tile.node,XY.project,Prod.fst_add,Prod.snd_add,
    add_assoc] <;> first | rw [hh a] | rw [hh b]

theorem grow_near (hu : Z ⊆ hood o s) (h : s+1 ≤ n) : Halo.grow Z 1 ⊆ hood o n := by
  intro z hz
  obtain ⟨y,hy,he⟩ := mem_biUnion.mp hz
  exact (((in_hood.mp (hu hy)).add (halo_near he)).mono h).cover

def cushionSet (A : Stage) (O : ι → Site L) (z : ι × Label) :=
  Halo.grow (hood (whereAt A O z) (10*edge z.2)) 1

def sensorSet (A : Stage) (O : ι → Site L) (z : Issue A ι) :=
  cushionSet A O (checkAt z)

def macroSet (A : Stage) (O : ι → Site L) :=
  univ.biUnion (fun i => hood (O i) (128*A.D))

omit [Fintype ι] in
theorem cushion_near (A : Stage) (O : ι → Site L) (z : ι × Label) :
    cushionSet A O z ⊆ hood (whereAt A O z) (11*edge z.2) :=
  grow_near (Subset.refl _) (by have : 0 < edge z.2 := by unfold edge;positivity
                                omega)

theorem Geometry.Ltop (g : Geometry A L) (hj : j ≤ A.top) : 2^j ≤ A.D :=
  Nat.pow_le_pow_right (by decide) (hj.trans g.child.le)

theorem corner_in (g : Geometry A L) (ht : sh ∈ A.allBook) (o : Site L) :
    corner A o sh ∈ arena o A.D := by
  have hh := (in_book.mp ht).2
  apply tile_inside_arena (hh.1.trans g.child.le) (in_sheet.mpr ⟨rfl,hh.2⟩)
  have he : 0 < edge sh := by unfold edge;positivity
  exact in_square.mpr ⟨0,in_grid.mpr (by simpa using he),congrFun shift_zero _⟩

theorem sensor_inside (g : Geometry A L) (O : ι → Site L) (z : Issue A ι) :
    sensorSet A O z ⊆ macroSet A O := by
  intro y hy
  have h₁ := arena_near (corner_in g z.2.property (O z.1))
  have h₂ := in_hood.mp (cushion_near A O (checkAt z) hy)
  change Flux.Near (11*edge z.2.val) (corner A (O z.1) z.2.val) y at h₂
  have h₃ : edge z.2.val ≤ A.D := g.Ltop (in_book.mp z.2.property).2.1
  exact mem_biUnion.mpr ⟨z.1,mem_univ _,((h₁.add h₂).mono (by omega)).cover⟩

omit [Fintype ι] in
theorem parent_inside (g : Geometry A L) (d₁ : Deck A B₁ O q) (i : ι) :
    perParent (domain d₁) A.n i ⊆ hood (O i) (128*A.D) := by
  apply grow_near (s:=32*A.D+side A.n)
  · apply biUnion_subset.mpr
    exact fun _ hz => points_nest (arena_near (lot_in (d₁ i) hz)) le_rfl
  have h₁ := g.Ltop (g.mid.trans g.last)
  have h₂ := g.span
  have h₃ := A.D_pos
  omega

end Hubbard.Compass
