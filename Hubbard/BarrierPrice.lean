module

public import Hubbard.TileScores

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


def tariff (A : Stage) (z : Issue A ι) :=
  powR A.x (1/1000) * if z.2.val.1 < A.splitAt then (edge z.2.val:ℝ) else (A.D:ℝ)

theorem deck_rate (A : Stage) : Tariff (tariff (ι:=ι) A) (lengthLog A) (intermediate A ι) A.x := by
  refine ⟨fun t => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · unfold tariff powR
    split <;> positivity
  · rw [tariff,ite_eq_left (in_intermediate.mp ht),exp_length]
  have hh := (in_book.mp (outside_intermediate.mp ht)).1
  rw [tariff,ite_eq_right (not_lt.mpr hh),← A.exp,powR,powR,← exp_add]
  exact (congrArg exp (by ring : 1/1000*A.x+A.x = 1001/1000*A.x)).le

omit [Fintype ι] in
theorem barrier_eq (A : Stage) (O : ι → Site L) (z : Issue A ι) :
    barrier A O z.1 z = zone A (O z.1) z.2.val :=
  ite_eq_left rfl

omit [Fintype ι] in
theorem barrier_else (h : i₀ ≠ z₂.1) :
    barrier A O i₀ z₂ = ∅ := ite_eq_right (Ne.symm h)

theorem barrier_size (A : Stage) (O : ι → Site L) (z : Issue A ι) :
    ∑ i, ((barrier A O i z).card:ℝ) = (zone A (O z.1) z.2.val).card := by
  rw [sum_eq_single_of_mem z.1 (mem_univ _),barrier_eq]
  intro i _ hi
  simp [barrier_else hi]

theorem barrier_area (g : Geometry A L) (v : VolumeBudget A)
    (z : Issue A ι) (hz : sizeOfTile A z < powR A.x (floorExp 0)) :
    (∑ i, ((barrier A O i z).card:ℝ)) ≤ powR A.x (1/1000)*sizeOfTile A z := by
  have ht : z ∈ intermediate A ι := by
    by_contra he
    have hu := v.tile_upper (Finset.mem_sdiff.mpr ⟨mem_univ z,he⟩)
    apply hz.not_ge
    refine le_trans ?_ hu
    rw [powR,powR,exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by norm_num [floorExp]) v.huge.nn
  have hw : edge z.2.val ≤ L+3 := (g.Ltop (band_in z |> mem_Icc.mp |>.2)).trans g.width
  rw [barrier_size,zone,ite_eq_left (in_intermediate.mp ht),tile,nodes_card _ hw,Nat.cast_pow,
    sizeOfTile]
  apply le_mul_of_one_le_left (by positivity)
  exact one_le_exp_iff.mpr (mul_nonneg (by norm_num) v.huge.nn)

theorem cut_zero (S : Finset (Site L)) (τ : Site L → Site L) (δ C M : ℝ) :
    cutPrice S ∅ τ δ C M = 0 := by simp [cutPrice,wall]

theorem wall_all {Q : Finset (Site L)} (hs : Q ⊆ Z) (τ : Site L → Site L) :
    wall Q Z τ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hx
  exact h₃ (iff_of_true (hs h₁) (hs h₂))

end Hubbard.Compass
