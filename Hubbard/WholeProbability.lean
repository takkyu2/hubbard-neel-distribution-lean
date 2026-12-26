module

public import Hubbard.TorusExponent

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

variable {b₀ N cut : ℕ} {I₀ : Finset ι}
variable {P : Atlas} {v₀ w₂ d₂ : ℝ} {p₀ : ProbabilityMeasure Axis}

variable {s₀ : Sample} {chain : ℕ → Sample}


def AllSmall (P : Atlas) (μ : Measure (Space (Site L))) (j : ℕ) :=
  ∀ o : Site L, μ.real (P.loss j o) ≤ exp (-costAt j)

theorem Atlas.singleton (h : Transfers cut μ) (hc : cut ≤ H) (hb : H ≤ b₀)
    (hn : N ≤ H) (h₀ : P.start N H b₀ μ) (h₁ : P.advances N H b₀ L)
    (hj : 2*H ≤ j) (hs : 128*2^j ≤ L+3) : AllSmall P μ j := by
  intro o
  have he : Flux.Spaced ({o} : Finset (Site L)) id (1024*2^j) := by
    intro i hi k hk hne
    exact (hne (by simp at hi hk;exact hi.trans hk.symm)).elim
  have ht := Atlas.unrestricted h hc hb hn h₀ h₁ hj hs (singleton_nonempty o) he
  simpa [Atlas.tail,Counts.joint] using ht

theorem AllSmall.global [IsProbabilityMeasure μ] (h : AllSmall P μ j)
    (ht : P.visible x j) (hx : 0 ≤ x) (hl : 2^j ≤ L+3) (hu : L+3 ≤ 256*2^j) :
    1 - XY.volume L * exp (-costAt j) ≤ μ.real {R | x^2 ≤ full R} := by
  let E : Set (Space (Site L)) := {R | x^2 ≤ full R}
  have hv : Eᶜ ⊆ ⋃ o : Site L, P.loss j o := by
    intro R hR
    by_contra hh
    exact hR (Atlas.observed ht hx hl hu fun o ho => hh (Set.mem_iUnion.mpr ⟨o,ho⟩))
  have he : μ.real Eᶜ ≤ XY.volume L * exp (-costAt j) := by
    apply (measureReal_mono hv).trans
    apply (measureReal_iUnion_fintype_le _).trans
    apply (sum_le_sum fun i _ => h i).trans_eq
    rw [sum_const,card_univ,nsmul_eq_mul]; rfl
  have hm : MeasurableSet E := measurableSet_le measurable_const
    (show Continuous (full (X:=Site L)) from radiusSq_cont _).measurable
  rw [measureReal_compl hm,probReal_univ] at he
  exact sub_le_comm.mp he

theorem AllSmall.limit (hp : Mixed.Uniform p₀) (hs : Strong chain) (hx : 0 ≤ x)
    (hv : ∀ᶠ j : ℕ in atTop, P.visible x j)
    (hh : ∀ᶠ i : ℕ in atTop, AllSmall P ((chain i).law p₀) (macroRank (chain i).L)) :
    Tendsto (fun i => (chain i).chance p₀ (x^2)) atTop (𝓝 1) := by
  have hl := macroRank_top.comp hs.volume
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp hl)
  have hb := (tendsto_const_nhds (x:=(1:ℝ))).sub ht
  rw [sub_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds ?_ ?_
  · filter_upwards [hh,hl.eventually total_error,hl.eventually hv,
      hs.volume.eventually (eventually_ge_atTop 128)] with i hi he hv hL
    let := (chain i).law_prob hp
    have hu := macroRank_upper (chain i).L
    have hm := macroRank_lower (L:=(chain i).L) (by omega)
    exact (sub_le_sub_left (he _ hu) 1).trans (hi.global hv hx (by omega) hu)
  exact Eventually.of_forall fun i => by
    let := (chain i).law_prob hp
    exact measureReal_le_one

end Hubbard.Compass
