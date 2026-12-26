module

public import Hubbard.SensorRegions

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


def Separate (A : Stage) (O : ι → Site L) := Flux.Spaced univ O (1024*A.D)

theorem Separate.layers (h : Separate A O) (g : Geometry A L) (hj : j ≤ A.top) :
    Scattered (layer A ι j) (whereAt A O) (2^j) :=
  layer_sep g.size (hj.trans g.child.le) h (by omega)

theorem Separate.local_layers (h : Separate A O) (g : RangeFit A L) (hj : j ≤ A.top) :
    Scattered (layer A.wide ι j) (whereAt A.wide O) (2^j) :=
  layer_sep g.wide (hj.trans (g.cal.geom.child.le.trans (Nat.le_succ _))) h
    (by rw [A.wide_D];omega)

theorem Separate.incidence (h : Separate A O) (g : Geometry A L) (hj : j ≤ A.top) :
    Degree (layer A ι j) (cushionSet A O) (priceFactor 11) := by
  apply (h.layers g hj).degree (by positivity) ((g.Ltop hj).trans g.width)
  intro t ht
  simpa only [edge_layer ht] using cushion_near A O t

omit [Fintype ι] in
theorem checkAt_injective : Function.Injective (checkAt (A:=A) (ι:=ι)) := by
  intro a b he
  exact Prod.ext (Prod.mk.inj he).1 (Subtype.ext (Prod.mk.inj he).2)

def band (A : Stage) := Icc A.middle A.top

omit [Fintype ι] in
theorem band_in (t : Issue A ι) : t.2.val.1 ∈ band A :=
  mem_Icc.mpr ⟨(in_book.mp t.2.property).1,(in_book.mp t.2.property).2.1⟩

theorem checkAt_in (t : Issue A ι) : checkAt t ∈ layer A ι t.2.val.1 :=
  in_layer.mpr (in_sheet.mpr ⟨rfl,(in_book.mp t.2.property).2.2⟩)

theorem Separate.sensor_degree (h : Separate A O) (g : Geometry A L) :
    Degree univ (sensorSet A O) ((band A).card * (priceFactor 11:ℝ)) := by
  intro y
  let _ : DecidableEq (Site L) := fun _ _ => Classical.propDecidable _
  let U := fun j => (layer A ι j).filter fun t => y ∈ cushionSet A O t
  have he : (univ.filter fun t => y ∈ sensorSet A O t).card ≤ ((band A).biUnion U).card := by
    refine card_le_card_of_injOn checkAt ?_ checkAt_injective.injOn
    intro t ht
    exact mem_biUnion.mpr ⟨_,band_in t,mem_filter.mpr ⟨checkAt_in t,(mem_filter.mp ht).2⟩⟩
  have hx : ∀ j ∈ band A, (U j).card ≤ priceFactor 11 := fun j hj =>
    Nat.cast_le (α:=ℝ) |>.mp (h.incidence g (mem_Icc.mp hj).2 y)
  have ht : (univ.filter fun t => y ∈ sensorSet A O t).card ≤ (band A).card * priceFactor 11 :=
    he.trans (card_biUnion_le.trans ((sum_le_sum hx).trans_eq (by simp)))
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr ht

omit [Fintype ι] in
theorem sensor_area (A : Stage) (O : ι → Site L) (t : Issue A ι) :
    (sensorSet A O t).card ≤ (23*edge t.2.val)^2 := by
  refine (card_le_card (cushion_near A O (checkAt t))).trans ((hood_card ..).trans ?_)
  apply Nat.pow_le_pow_left
  change 2*(11*edge t.2.val)+1 ≤ _
  have ht : 0 < edge t.2.val := by unfold edge;positivity
  omega

theorem macro_card (A : Stage) (O : ι → Site L) :
    (macroSet A O).card ≤ Fintype.card ι * (257*A.D)^2 := by
  have hb (i : ι) (_ : i ∈ univ) : (hood (O i) (128*A.D)).card ≤ (257*A.D)^2 :=
    (hood_card ..).trans (Nat.pow_le_pow_left (by have := A.D_pos;omega) _)
  exact card_biUnion_le.trans ((sum_le_sum hb).trans_eq (by simp))

theorem lot_card (g : Geometry A L) (r : Pick A B₁ o q) :
    (lot r).card ≤ (64*A.D)^2 :=
  (card_le_card (lot_in r)).trans_eq (nodes_card _ g.size)

end Hubbard.Compass
