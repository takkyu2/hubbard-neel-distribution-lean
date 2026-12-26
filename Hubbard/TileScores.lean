module

public import Hubbard.DeckPlots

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


theorem Geometry.band_low (g : Geometry A L) (hj : j ∈ band A) : A.bottom ≤ j :=
  g.order.trans (g.second.trans (g.third.trans (mem_Icc.mp hj).1))

omit [Fintype ι] in
theorem penalty_regular (g : Calibrated A L) (r : Pick A B₁ o q) (ht : sh ∈ A.allBook) :
    Continuous (penalty r sh) ∧ ∀ R, 0 ≤ penalty r sh R := by
  have hh := band_in (A:=A) (ι:=Unit) ((),⟨sh,ht⟩)
  rcases penalty_cases r sh with he|⟨z,p,he⟩
  · rw [he]
    exact ⟨continuous_const,fun _ => le_rfl⟩
  have hu := g.bell_law (sh:=sh) (g.geom.band_low hh) (mem_Icc.mp hh).2 o z p
  rw [he]
  exact ⟨hu.cont,hu.nn⟩

theorem slope_cost (hd : 0 < δ) (hs : 0 < s)
    (h : 4*(3+4*C*(side n:ℝ)^2) ≤ b * δ) :
    2*(modulus C n s/(δ/2)) ≤ b * ((s:ℝ)^2)⁻¹ := by
  rw [modulus,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  field_simp
  linarith only [h]

omit [Fintype ι] in
theorem charge_slope (g : Calibrated A L) (v : VolumeBudget A) (he : Even (L+3))
    (d₁ : Deck A B₁ O q) (z : Issue A ι) :
    Slope (squareBox he) (sensorSet A O z) (charge d₁ z)
      (halfSmall A.x * (sizeOfTile A z)⁻¹) := by
  have hh := band_in z
  have ht := g.geom.band_low hh
  have hs := (mem_Icc.mp hh).2
  unfold charge
  rcases penalty_cases (d₁ z.1) z.2.val with hx|⟨y,p,hx⟩
  · rw [hx]
    intro i j r r' _
    rw [sub_self,abs_zero]
    split
    · unfold halfSmall powR sizeOfTile
      positivity
    exact le_rfl
  rw [hx]
  have hb := g.bell_law (sh:=z.2.val) ht hs (O z.1) y p
  refine Cascade.expand (hb.slope he) (Subset.refl _) ?_ ?_
  · have hd := hb.positive
    have hc := g.nonneg
    unfold modulus
    positivity
  exact slope_cost (g.cushion _ ht hs).scale (by unfold edge;positivity) (v.sensitivity _ hh)

theorem Separate.scores (h : Separate A O) (v : VolumeBudget A)
    (g : Calibrated A L) (he : Even (L+3)) (d₁ : Deck A B₁ O q) :
    Scores (squareBox he) A.x (sensorSet A O) (sizeOfTile A) (charge d₁) := by
  refine ⟨v.huge,fun y => (h.sensor_degree g.geom y).trans v.mult,
    v.tile_lower,?_,charge_slope g v he d₁⟩
  intro z
  unfold sizeOfTile
  refine le_trans ?_ (mul_le_mul_of_nonneg_right v.broad (by positivity))
  rw [← mul_pow]
  exact_mod_cast sensor_area A O z

end Hubbard.Compass
