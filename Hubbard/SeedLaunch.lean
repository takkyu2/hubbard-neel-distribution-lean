module

public import Hubbard.SmallSeeds
public import Hubbard.Success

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


structure SeedBounds (p : ProbabilityMeasure Axis) (v w b : ℝ) (N : ℕ) : Prop where
  uniform : Mixed.Uniform p
  pos : 0 < v
  size : ∀ j, N ≤ j → startSize v w b j
  rate : ∀ j, N ≤ j → ∃ r, 0 < r ∧ Signal.Initial p (v^2) w (j+7) (j/2) r
  discount : ∀ k, N ≤ k → ∀ j, 2*j ≤ k →
    Signal.cutoff * log (frameSize k)^2 ≤ (6/5:ℝ)^k * tolerance (j+7)^2

theorem seedBounds_at (hp : Mixed.Uniform p₀)
    (hm : MeasurePreserving opposite (ref p₀) (ref p₀))
    (hv : 0 < v₀) (hw : v₀^2 < w₂) (hr : w₂ < Hubbard.R^2) (hb : b < v₀) :
    ∀ᶠ N : ℕ in atTop, SeedBounds p₀ v₀ w₂ b N := by
  obtain ⟨n₁,h₁⟩ := eventually_atTop.1 (startSize_at hv hw hb)
  obtain ⟨n₂,h₂⟩ := eventually_atTop.1 seed_discount
  obtain ⟨n₃,h₃⟩ := eventually_atTop.1 half_ready
  obtain ⟨n₄,h₄⟩ := eventually_atTop.1 (Signal.initial hp hm (sq_nonneg v₀) hw hr)
  filter_upwards [eventually_ge_atTop n₁,eventually_ge_atTop n₂,
    eventually_ge_atTop n₃,eventually_ge_atTop n₄] with N ha hb hc hd
  refine ⟨hp,hv,fun j hj => h₁ j (ha.trans hj),?_,fun k hk => h₂ k (hb.trans hk)⟩
  intro j hj
  obtain ⟨r,hr,hi⟩ := h₄ (j+7) (by omega)
  exact ⟨r,hr,hi (j/2) (by omega) (h₃ _ (hc.trans hj))⟩

theorem frame_mono : Monotone frameSize :=
  fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) h)) _

variable {s₀ : Sample} {chain : ℕ → Sample}

theorem SeedBounds.finite (h : SeedBounds p₀ v₀ w₂ b N) (hp : SimpleSeeds P b N H)
    (hl : 12*frameSize b₀ ≤ s₀.L+3) (hj : N ≤ j) (hj' : j ≤ H)
    (hi : Signal.Initial p₀ (v₀^2) w₂ (j+7) (j/2) r)
    (hs : s₀.rate ≤ min r (Signal.margin (frameSize b₀)))
    {a : κ → Site s₀.L} (hw : Flux.Spaced W₁ a (1024*2^j))
    (ha : Within H b₀ j W₁ a) :
    P.tail (s₀.law p₀) j W₁ a := by
  obtain ⟨k,ι,F,x,hk,hk',hle,_,sp,hn,near⟩ := ha
  have hT : 4 ≤ frameSize k := by
    have := frame_mono (Nat.zero_le k)
    exact le_trans (by decide : 4 ≤ frameSize 0) this
  have hs' := frame_mono hk'
  have hN := seed_numbers (h.discount k (by omega) j (by omega)) (by omega) hn
  have ha' := seed_blocks hle sp hw near
  have ht := hi s₀.even hT hs' hl ha' hN s₀.ht s₀.hu hs s₀.gs
  have he : 2*2^(j+7) ≤ s₀.L+3 := by have := ha'.small;omega
  let : IsProbabilityMeasure (s₀.law p₀) := s₀.law_prob h.uniform
  apply (measureReal_mono (μ:=s₀.law p₀)
    (seed_fails (a₁:=a) (h.size j hj) hp hj hj' h.pos he)).trans
  exact ht.trans (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (rate_cost _) (Nat.cast_nonneg _))))

theorem SeedBounds.start (h : SeedBounds p₀ v₀ w₂ b N) (hp : SimpleSeeds P b N H)
    (hs : Strong chain) (b₀ : ℕ) : ∀ᶠ i : ℕ in atTop, P.start N H b₀ ((chain i).law p₀) := by
  have ht : ∀ᶠ i : ℕ in atTop, ∀ j ∈ Icc N H, ∃ r,
      Signal.Initial p₀ (v₀^2) w₂ (j+7) (j/2) r ∧
      (chain i).rate ≤ min r (Signal.margin (frameSize b₀)) := by
    apply (eventually_all_finset _).mpr
    intro j hj
    obtain ⟨r,hr,hi⟩ := h.rate j (mem_Icc.mp hj).1
    filter_upwards [hs.ratio.eventually_le_const (lt_min hr (Signal.margin_pos (frameSize b₀)))]
      with i he using ⟨r,hi,he⟩
  filter_upwards [ht,hs.volume.eventually (eventually_ge_atTop (12*frameSize b₀))] with i hi hl
  intro j hj hj' κ W a hw ha
  obtain ⟨r,hr,he⟩ := hi j (mem_Icc.mpr ⟨hj,hj'⟩)
  exact h.finite hp (le_trans hl (Nat.le_add_right _ 3)) hj hj' hr he hw ha

end Hubbard.Compass
