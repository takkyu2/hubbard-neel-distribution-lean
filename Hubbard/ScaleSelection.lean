module

public import Hubbard.WholeProbability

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


/-- Pure scale selection. It does not quantify over ground states, couplings,
measurement laws or even probability measures. -/
def ScaleSelection : Prop :=
  ∀ x b : ℝ, 0 < x → x < b → ∀ N : ℕ, ∃ (H b₀ : ℕ) (P : Atlas),
    N ≤ H ∧ H ≤ b₀ ∧ SimpleSeeds P b N H ∧
    (∀ L, P.advances N H b₀ L) ∧ (∀ᶠ j in atTop, P.visible x j)

theorem ScaleSelection.success (h : ScaleSelection)
    (hp : Mixed.Uniform p₀) (hm : MeasurePreserving opposite (ref p₀) (ref p₀))
    (hs : Strong chain) (hx : 0 < x) (hb : x < b) (hv : b < v₀)
    (hw : v₀^2 < w₂) (hr : w₂ < Hubbard.R^2) :
    Tendsto (fun i => (chain i).chance p₀ (x^2)) atTop (𝓝 1) := by
  obtain ⟨cut,hcut⟩ := transfers hp hm
  obtain ⟨N,hN,hn⟩ := ((seedBounds_at hp hm ((hx.trans hb).trans hv) hw hr hv).and
    (eventually_ge_atTop cut)).exists
  obtain ⟨H,b₀,P,hH,hb₀,hp',ha,he⟩ := h x b hx hb N
  apply AllSmall.limit hp hs hx.le he
  filter_upwards [hN.start hp' hs b₀,hs.ratio.eventually_le_const zero_lt_one,
    hs.volume.eventually (eventually_ge_atTop 128),
    (macroRank_top.comp hs.volume).eventually (eventually_ge_atTop (2*H))] with i hstart h₁ h₂ h₃
  have h₄ : Transfers cut ((chain i).law p₀) :=
    hcut (chain i).even (chain i).hu (div_pos (chain i).ht (chain i).hu) h₁ (chain i).gs
  exact Atlas.singleton h₄ (hn.trans hH) hb₀ hH hstart (ha _) h₃ (macroRank_lower (by omega))

theorem ScaleSelection.signal (h : ScaleSelection)
    (hp : Mixed.Uniform p₀) (hm : MeasurePreserving opposite (ref p₀) (ref p₀)) :
    LargeSignal p₀ := by
  intro chain hs v hv hr
  have ht := (sqrt_lt hv.le radius_nonneg).mpr hr
  obtain ⟨b,hb,hb'⟩ := exists_between ht
  obtain ⟨w,hw,hw'⟩ := exists_between hb'
  have hx := sqrt_pos.mpr hv
  obtain ⟨c,hc,hc'⟩ := exists_between (pow_lt_pow_left₀ hw' ((hx.trans hb).trans hw).le
    (by decide : (2:ℕ) ≠ 0))
  simpa only [sq_sqrt hv.le] using h.success hp hm hs hx hb hw hc hc'

theorem ScaleSelection.lower (h : ScaleSelection) : LowerComparison := by
  intro chain hs
  by_cases hr : 0 < Hubbard.R
  · obtain ⟨p,hp⟩ := Mixed.uniform_of_family sphere_family symmetric_exists hr
    exact (h.signal (symmetric_uniform hp) (symmetric_preserve p)).lower
      (symmetric_uniform hp) chain hs
  have he := le_antisymm (le_of_not_gt hr) radius_nonneg
  rw [gamma_eq.1,he]
  norm_num
  have hb := (isBoundedUnder_of_eventually_le
    (f:=atTop) (u:=fun n => (chain n).Q) (Eventually.of_forall fun n => (chain n).Q_bound.2)).isCoboundedUnder_ge
  exact le_liminf_of_le hb (Eventually.of_forall fun n => (chain n).Q_bound.1)

end Hubbard.Compass
