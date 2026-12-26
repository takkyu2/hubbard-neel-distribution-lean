module

public import Hubbard.CanopyChart

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}
variable {ι : Type} {I J : Finset ι} {f g : ι → Vector} {w₀ w₁ : ι → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {q : Plane} {ℓ : ℝ}
open Weave LocalTurn.Tile
open XY hiding single energy term Near grid
variable {L s D n k j l K H : ℕ} {o y₀ z₀ i : Site L} {C A : ℝ} {R R' : Space (Site L)}
open Signal
variable {F : Site L → E} {t₀ : Signal.Index}

variable {B J₀ : Finset (Site L)} {ρ ζ α β ξ : ℝ}

variable {F₀ : Finset Plane} {D₀ : ℕ}

open Flux

variable {T U V : Rule} {he : Even (L+3)}

variable {W : Rule} {z₁ : Site L}

variable {S : ℕ → Rule} {φ : ℕ → ℝ} {j₀ j₁ j₂ : ℕ}

variable {Y₁ : Type} {rank : ι → ℕ} {q₁ : Site L → Y₁} {D₂ : ι → Finset (Site L)}
    {A₀ B₀ Z : Finset (Site L)} {b₀ n₀ : ℕ}



theorem reserve_limit (ha : 0 ≤ α) (T : Rule) :
    0 ≤ reserve α T ∧ reserve α T ≤ α := by
  unfold reserve
  split <;> exact ⟨by first | assumption | exact le_rfl,by first | assumption | exact le_rfl⟩

theorem error_reserve (ht : T.tol ≤ α) : errorAt T ≤ reserve α T := by
  unfold errorAt reserve
  split
  · exact le_rfl
  exact ht

theorem AtLevel.stable (g : AtLevel S F₀ C h R k o) (hp : p ∈ F₀)
    (ha : ‖point R (2^k) o-p.a‖ ≤ h) :
    ‖lift p (point R (2^k) o)-(pin S p C R k o).value‖ ≤ errorAt (S k) := by
  obtain ⟨z,hz,hw⟩ := g
  exact hw.error hp (hz.mono (by omega)) ha

theorem AtLevel.start (g : AtLevel S F₀ C h R k o) (ht : Sound (S k) h) (hp : p ∈ F₀)
    (ha : ‖point R (2^k) o-p.a‖ ≤ h/64) (hd : (S k).tol ≤ h/32) :
    ‖(pin S p C R k o).value‖ ≤ h/16 ∧
      Here p h (pin S p C R k o).value 0 (pin S p C R k o) := by
  have hh := ht.nn
  have hm := ha.trans (by linarith : h/64 ≤ h)
  have hg := g.stable hp hm
  obtain ⟨z,hz,hw⟩ := g
  have hl := (pole_bound ht.narrow (hw.unit ht.pos (hz.mono (by omega))) hm).2
  have he := (norm_le_norm_sub_add _ _).trans
    (add_le_add ((norm_sub_rev ..).le.trans hg) hl)
  have h₁ : errorAt (S k) ≤ h/32 := by unfold errorAt;split <;> linarith
  exact ⟨he.trans (by linarith only [ha,h₁]),ha.trans (by linarith),
    by rw [sub_self,norm_zero]⟩



/-- The last coordinate error can use the reserve at its own level.
This avoids paying twice when a chain ends on a seed. -/
theorem Band.allowance (H : Band L S φ h α j₀ l)
    (hj : j₀ ≤ j) (hk : j ≤ k) (hl : k ≤ l) :
    (credit S φ α k-credit S φ α j)+errorAt (S j) ≤
      φ k-φ j₀+reserve α (S k) := by
  unfold credit
  linarith only [H.flow le_rfl (hk.trans hl) hj,
    error_reserve (H.price j hj (hk.trans hl))]



theorem Band.bridge (H : Band L S φ h α j₀ l) (hp : p ∈ F₀)
    (hj : j₀ ≤ j) (hb : j ≤ n) (hk : n ≤ k) (hl : k ≤ l)
    (hg : Tower S F₀ C h R n k o) (hf : Tower S F₀ C h R j n y₀)
    (hn : Flux.Near (2*2^n) o y₀) :
    Link p h (pin S p C R k o) (pin S p C R j y₀)
      (credit S φ α k - credit S φ α j + fee (S n)) := by
  have hi := hj.trans hb
  have hu := hk.trans hl
  have hu₀ := H.climb hp hi hl hk hg
  have hg₀ := H.climb hp hj hu hb hf
  have ho := (hg n le_rfl hk).across (H.sound n hi hu) hp hn
  exact ((hu₀.symm.trans ho).trans hg₀.symm).mono (le_of_eq (by ring))

structure Reach (S : ℕ → Rule) (p : Plane) (C : ℝ) (R : Space (Site L))
    (o : Site L) (j : ℕ) (h : ℝ) (a : Vector) (b : ℝ) : Prop where
  long : (S j).base ≤ mag (sample R (2^j) o)
  near : ‖point R (2^j) o-p.a‖ ≤ h/2
  angle : ‖lift p (point R (2^j) o)-a‖ ≤ b



theorem Band.finish (H : Band L S φ h α j₀ l) (hp : p ∈ F₀)
    (hj : j₀ ≤ j) (hb : j ≤ n) (hk : n ≤ k) (hl : k ≤ l)
    (hg : Tower S F₀ C h R n k o) (hf : Tower S F₀ C h R j n y₀)
    (hn : Flux.Near (2*2^n) o y₀)
    (ha : ‖a‖ ≤ h/16) (hz : Here p h a d (pin S p C R k o))
    (hc : d+fee (S n)+(φ k-φ j₀)+reserve α (S k) ≤ b) (he : b ≤ h/16) :
    Reach S p C R y₀ j h a b := by
  have ht := H.bridge hp hj hb hk hl hg hf hn
  have hx := H.allowance hj (hb.trans hk) hl
  have hv := H.sound j hj (hb.trans (hk.trans hl))
  have hi := ht.forth _ ha _ (by linarith only [hc,he,hx,hv.err.1]) hz
  have h₀ := hf j le_rfl hb
  have h₁ := h₀.stable hp (hi.1.trans (by linarith only [hv.nn]))
  obtain ⟨z,hz',hw⟩ := h₀
  exact ⟨hw.long _ (hz'.mono (by omega)),hi.1,
    (two_norm h₁ hi.2).trans (by linarith only [hx,hc])⟩


end Hubbard.Compass
