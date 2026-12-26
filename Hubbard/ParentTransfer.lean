module

public import Hubbard.ParentEstimate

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


theorem logEdge_eq (j : ℕ) : logEdge j = j*log 2 := by
  simp [logEdge, log_pow]

theorem logEdge_top : Tendsto logEdge atTop atTop := by
  simp_rw [show logEdge = fun j : ℕ => j*log 2 from funext logEdge_eq]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos (by norm_num))

def Transfers (cut : ℕ) (μ : Measure (Space (Site L))) : Prop :=
  ∀ {A : Stage} {B₁ : Allowance}, cut ≤ A.rank → Prepared A B₁ L →
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (O : ι → Site L), Separate A O →
      Children A O μ → μ.real (parentEvent A O) ≤ exp (-(Fintype.card ι * costAt A.rank))

/-- One lower-tail induction step for the canonical electron Hamiltonian.
The rank cutoff does not depend on the torus, the amplitudes or their ratio. -/
theorem transfers {ρ : ProbabilityMeasure Axis} (hp : Mixed.Uniform ρ)
    (hm : MeasurePreserving opposite (ref ρ) (ref ρ)) :
    ∃ cut, ∀ {L : ℕ} {t u : ℝ} (he : Even (L+3)), 0 < u → 0 < t/u → t/u ≤ 1 →
      ∀ {φ : Electron.Ket (Site L)}, Electron.Ground (squareBox he) (spinOrder _) t u φ →
      Transfers cut (outcomes (squareBox he) (spinOrder _) φ ρ) := by
  obtain ⟨cut,hcut⟩ := eventually_atTop.1 (logEdge_top.eventually (layoutBound_at hp hm))
  refine ⟨cut,?_⟩
  intro L t u he hu ht ht' φ hg A B₁ hc g ι _ _ O hs h
  let := prob_outcomes (squareBox he) (spinOrder _) φ hp hg.1
  exact parent_bound he g hs h (hcut _ hc he rfl g.stage hu ht ht' hg O hs h)

def failures (A : Stage) (W : Finset κ) (a : κ → Site L) :=
  joint W (fun t => A.loss A.rank (a t))

theorem Transfers.finite {cut : ℕ} (h : Transfers cut μ) (hc : cut ≤ A.rank)
    (g : Prepared A B₁ L) (hu : A.strict A.rank = A.target) (hw : W₁.Nonempty)
    (hs : Flux.Spaced W₁ a₁ (1024*A.D)) (hi : Children A (fun i : W₁ => a₁ i) μ) :
    μ.real (failures A W₁ a₁) ≤ exp (-(W₁.card*costAt A.rank)) := by
  let O : W₁ → Site L := fun i => a₁ i
  letI : Nonempty W₁ := Finset.nonempty_coe_sort.mpr hw
  have sp : Separate A O := fun i _ j _ hij => hs i.property j.property (Subtype.val_injective.ne hij)
  have he : failures A W₁ a₁ = parentEvent A O := by
    unfold failures Stage.loss
    rw [hu]
    ext R
    exact ⟨fun h => Set.mem_iInter₂.mpr fun i _ => Set.mem_iInter₂.mp h i i.property,
      fun h => Set.mem_iInter₂.mpr fun i hi => Set.mem_iInter₂.mp h ⟨i,hi⟩ (mem_univ _)⟩
  rw [he, ← Fintype.card_coe]
  exact h hc g O sp hi

end Hubbard.Compass
