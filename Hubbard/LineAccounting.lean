module

public import Hubbard.ViolationCounts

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


def hit (A : Stage) (O : ι → Site L) (t : ι × Label) :=
  lost A (O t.1) t.2

def lengthAt (A : Stage) (O : ι → Site L) (j : ℕ) (R : Space (Site L)) :=
  (2:ℝ)^j * Counts.count (layer A ι j) (hit A O) R

def chargeTo (A : Stage) (O : ι → Site L) (k d : ℕ) (R : Space (Site L)) :=
  (A.n:ℝ)^d * ∑ j ∈ Icc A.middle k, lengthAt A O j R

theorem Separate.middle_samples (h : Separate A O) (g : Geometry A L) (hj : j ∈ band A) :
    Samples A O j (layer A ι j) (whereAt A O) (hit A O) := by
  have hh := (mem_Icc.mp hj).2
  refine ⟨g.band_low hj,hh,h.layers g hh,?_,?_⟩
  · intro t ht
    have hx := sheet_book (mem_Icc.mp hj).1 hh (in_layer.mp ht)
    exact ⟨t.1,(arena_near (corner_in g hx (O t.1))).mono (by omega)⟩
  intro t ht
  exact congrArg (fun l => A.loss l (whereAt A O t)) (in_sheet.mp (in_layer.mp ht)).1

theorem TailBudget.layer_size (v : TailBudget A) (ι : Type) [Fintype ι] (j : ℕ) :
    Cascade.Bulk A.x (Fintype.card ι) (layer A ι j).card 3 := by
  rw [Cascade.Bulk,Compass.layer_size,Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (show (((lanes A j)^2:ℕ):ℝ) ≤ (64*A.D)^2 by
    exact_mod_cast Nat.pow_le_pow_left (lanes_le A j) 2).trans (v.volume.per.trans
      (powR_mono v.volume.huge.nn (by norm_num)))

theorem lengthAt_eq (A : Stage) (O : ι → Site L) (j : ℕ) (R : Space (Site L)) :
    lengthAt A O j R =
      ∑ i, ∑ t ∈ sheet A j, if R ∈ lost A (O i) t then (edge t:ℝ) else 0 := by
  rw [lengthAt,Counts.count,failed,← sum_boole,layer,sum_product,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hh := (in_sheet.mp ht).1
  by_cases he : R ∈ lost A (O i) t <;> simp [hit,edge,hh,he]

theorem split_sheet (A : Stage) (F : Finset ℕ) :
    (F : Set ℕ).PairwiseDisjoint (sheet A) := by
  intro a _ b _ hn
  exact disjoint_left.mpr fun _ ha hb => hn
    ((in_sheet.mp ha).1.symm.trans (in_sheet.mp hb).1)

theorem length_total (A : Stage) (O : ι → Site L) (k : ℕ) (R : Space (Site L)) :
    ∑ j ∈ Icc A.middle k, lengthAt A O j R =
      ∑ i, (bill (failed (book A A.middle k) (lost A (O i)) R):ℝ) := by
  simp only [lengthAt_eq]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [bill,failed,Nat.cast_sum,sum_filter,book,sum_biUnion (split_sheet ..)]

theorem low_eq (g : Geometry A L) (R : Space (Site L)) (o : Site L) :
    failed (book A A.middle A.fine) (lost A o) R = lowList A (flawed A o R) := by
  ext t
  simp only [failed,flawed,lowList,Stage.allBook,mem_filter,in_book]
  exact ⟨fun ⟨⟨h₁,h₂,h₃⟩,h₄⟩ => ⟨⟨⟨h₁,h₂.trans g.last,h₃⟩,h₄⟩,h₂⟩,
    fun ⟨⟨⟨h₁,_,h₃⟩,h₄⟩,h₂⟩ => ⟨⟨h₁,h₂,h₃⟩,h₄⟩⟩

end Hubbard.Compass
