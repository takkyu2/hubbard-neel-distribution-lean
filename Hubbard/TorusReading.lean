module

public import Hubbard.WindowAverage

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


omit [NormedSpace ℝ E] in
theorem steps_distance (hd : ∀ y z, Flux.Near s y z → ‖F y-F z‖ ≤ d)
    (o : Site L) (n : ℕ) (v : Signal.Index) (hv : v ∈ Signal.grid (n*s+1)) :
    ‖F o-F (walk o v)‖ ≤ n*d := by
  induction n generalizing v with
  | zero =>
    have he : v = (0,0) := by
      rw [in_grid] at hv
      exact Prod.ext (by dsimp;omega) (by dsimp;omega)
    simp [he,walk,LocalTurn.Tile.node]
    change F o - F (o + 0) = 0
    simp
  | succ n ih =>
    let u := (min v.1 s,min v.2 s)
    let w := (v.1-s,v.2-s)
    rw [in_grid,Nat.succ_mul] at hv
    have hu : u ∈ Signal.grid (s+1) := in_grid.mpr (by dsimp [u];omega)
    have hw : w ∈ Signal.grid (n*s+1) := in_grid.mpr (by dsimp [w];omega)
    have he : w+u = v := by ext <;> simp [w,u]
    have ht := two_norm (ih _ hw) (hd _ _ (near_shift (walk o w) hu))
    rw [walk_walk,he] at ht
    simpa [add_mul] using ht

omit [NormedSpace ℝ E] in
theorem across_torus (hd : ∀ y z, Flux.Near (8*s) y z → ‖F y-F z‖ ≤ d)
    (hl : L+3 ≤ 256*s) (y z : Site L) : ‖F y-F z‖ ≤ 32*d := by
  have hz : z ∈ points y (L+3) := by rw [all_origins]; exact mem_univ _
  obtain ⟨v,hv,rfl⟩ := in_square.mp hz
  have he : v ∈ Signal.grid (32*(8*s)+1) := by rw [in_grid] at hv ⊢;omega
  simpa only [Nat.cast_ofNat] using steps_distance hd y 32 v he

theorem all_good (hs : 0 < s) (hl : s ≤ L+3) (hu : L+3 ≤ 256*s)
    (hp : 0 < T.base) (h : ∀ o, Good T F₀ C b R s o) :
    T.base - 192*T.diam ≤ mag (mean univ (sample R s)) := by
  have h₁ (y : Site L) : T.base ≤ mag (sample R s y) := (h y).long y (.refl ..)
  have h₂ (y z : Site L) (hz : Flux.Near (8*s) y z) :
      ‖point R s y - point R s z‖ ≤ T.diam := (h y).diam y (.refl ..) z hz
  have hd : 0 ≤ T.diam := (norm_nonneg _).trans (h₂ 0 0 (.refl ..))
  have he := aligned_mean (f:=sample R s) univ_nonempty (dir_unit (hp.trans_le (h₁ 0))) hp.le
    (show 0 ≤ 32*T.diam by positivity) (fun i _ => h₁ i)
    (fun i _ => sample_mag _ _ hs hl) (fun i _ => across_torus h₂ hu i 0)
  linarith only [he]

def Atlas.visible (P : Atlas) (x : ℝ) (j : ℕ) : Prop :=
  ∃ c ε : ℝ, Cushion (P.strict j) (P.h/16) c (P.width j) ε ∧
    x + 192*((P.strict j).diam + ε) ≤ (P.strict j).base-ε

theorem Atlas.observed (ht : P.visible x j) (hx : 0 ≤ x)
    (hl : 2^j ≤ L+3) (hu : L+3 ≤ 256*2^j) (hh : ∀ o, R ∉ P.loss j o) :
    x^2 ≤ full R := by
  obtain ⟨c,ε,hc,he⟩ := ht
  have hv (o : Site L) : Good ((P.strict j).relax ε) P.F P.C (P.h/16/2) R (2^j) o :=
    hc.usable (lt_of_le_of_lt (by apply not_lt.mp; exact hh o)
      (show (0:ℝ) < 3/4 by norm_num))
  rw [full_windows R (by positivity) hl]
  exact pow_le_pow_left₀ hx ((le_sub_iff_add_le.mpr he).trans
    (all_good (by positivity) hl hu (hc.pos.trans_le hc.length) hv)) 2

end Hubbard.Compass
