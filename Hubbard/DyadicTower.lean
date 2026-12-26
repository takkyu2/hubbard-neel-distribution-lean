module

public import Hubbard.SharedAscent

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



def reserve (α : ℝ) (T : Rule) := if T.seed then (0:ℝ) else α

theorem reserve_pay (h : T.seed = false → U.seed = false)
    (hu : U.tol ≤ α) :
    toll T U ≤ reserve α U-reserve α T := by
  cases ht : T.seed
  · simp [toll,reserve,ht,h ht]
  cases he : U.seed <;> simp [toll,reserve,errorAt,ht,he,hu]

/-- Conditions independent of the record for a range of dyadic exponents. -/
structure Band (L : ℕ) (S : ℕ → Rule) (φ : ℕ → ℝ) (h α : ℝ) (j₀ j₁ : ℕ) : Prop where
  size : 2^j₁ ≤ L+3
  nn : 0 ≤ α
  sound : ∀ i, j₀ ≤ i → i ≤ j₁ → Sound (S i) h
  price : ∀ i, j₀ ≤ i → i ≤ j₁ → (S i).tol ≤ α
  compatible : ∀ i, j₀ ≤ i → i < j₁ → Matches (S i) (S (i+1))
  mono : ∀ i, j₀ ≤ i → i < j₁ → (S i).seed = false → (S (i+1)).seed = false
  drift : ∀ i, j₀ ≤ i → i < j₁ → fee (S i) + fee (S (i+1)) ≤ φ (i+1)-φ i

def AtLevel (S : ℕ → Rule) (F₀ : Finset Plane) (C h : ℝ) (R : Space (Site L)) (i : ℕ)
    (y : Site L) :=
  ∃ z, Flux.Near (2^i) z y ∧ Good (S i) F₀ C h R (2^i) z

def pin (S : ℕ → Rule) (p : Plane) (C : ℝ) (R : Space (Site L)) (i : ℕ) :=
  mark (S i) p C R (2^i)

def credit (S : ℕ → Rule) (φ : ℕ → ℝ) (α : ℝ) (i : ℕ) :=
  φ i + reserve α (S i)



theorem AtLevel.across (g : AtLevel S F₀ C h R k o) (ht : Sound (S k) h) (hp : p ∈ F₀)
    (hy : Flux.Near (2*2^k) o y₀) :
    Link p h (pin S p C R k o) (pin S p C R k y₀) (fee (S k)) := by
  obtain ⟨z,hz,hw⟩ := g
  exact hw.across ht hp (hz.mono (by omega)) ((hz.add hy).mono (by omega))

theorem Band.up (H : Band L S φ h α j₀ j₁) (hp : p ∈ F₀)
    (hl : j₀ ≤ k) (hu : k < j₁) (hg : AtLevel S F₀ C h R k o)
    (hg' : AtLevel S F₀ C h R (k+1) o) :
    Link p h (pin S p C R k o) (pin S p C R (k+1) o)
      (credit S φ α (k+1) - credit S φ α k) := by
  obtain ⟨z,hz,g⟩ := hg
  obtain ⟨y,hy,g'⟩ := hg'
  have hm := H.mono k hl hu
  have hs : 2*2^k ≤ L+3 := by
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by norm_num) hu).trans H.size
  unfold pin
  rw [pow_succ'] at g' hy ⊢
  have hb := H.sound (k+1) (by omega) hu
  refine (g.up g' (H.sound k hl hu.le) hb hp (H.compatible k hl hu) hm (hz.mono (by omega))
    (hy.mono (by omega)) (by positivity) hs).mono ?_
  unfold credit
  linarith only [H.drift k hl hu,reserve_pay hm (H.price _ (by omega) hu)]



def Tower (S : ℕ → Rule) (F₀ : Finset Plane) (C h : ℝ) (R : Space (Site L)) (k l : ℕ)
    (o : Site L) :=
  ∀ i, k ≤ i → i ≤ l → AtLevel S F₀ C h R i o

theorem Band.climb (H : Band L S φ h α j₀ j₁) (hp : p ∈ F₀)
    (hl : j₀ ≤ k) (hu : l ≤ j₁) (hk : k ≤ l)
    (hg : Tower S F₀ C h R k l o) :
    Link p h (pin S p C R k o) (pin S p C R l o)
      (credit S φ α l - credit S φ α k) := by
  induction l, hk using Nat.le_induction with
  | base => rw [sub_self];exact Link.refl ..
  | succ l hl' ih =>
    have hx := ih (by omega) (fun i hi hi' => hg _ hi (by omega))
    have hy := H.up hp (hl.trans hl') hu (hg _ hl' (by omega)) (hg _ (by omega) le_rfl)
    exact (hx.trans hy).mono (le_of_eq (by ring))



theorem Band.jump (H : Band L S φ h α j₀ j₁) (hp : p ∈ F₀)
    (hl : j₀ ≤ k) (hu : l ≤ j₁) (hk : k ≤ l)
    (hx : Tower S F₀ C h R k l o) (hy : Tower S F₀ C h R k l y₀)
    (hn : Flux.Near (2*2^l) o y₀) :
    Link p h (pin S p C R k o) (pin S p C R k y₀)
      (2*(credit S φ α l - credit S φ α k) + fee (S l)) := by
  have h := (hx l hk le_rfl).across (H.sound l (hl.trans hk) hu) hp hn
  exact (((H.climb hp hl hu hk hx).trans h).trans (H.climb hp hl hu hk hy).symm).mono
    (le_of_eq (by ring))

theorem Band.flow (H : Band L S φ h α j₀ j₁) (hl : j₀ ≤ k) (hu : l ≤ j₁) (hk : k ≤ l) :
    φ k ≤ φ l := by
  induction l, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ l hl' ih =>
    exact (ih (by omega)).trans (sub_nonneg.mp
      ((add_nonneg (H.sound l (hl.trans hl') (by omega)).fee
        (H.sound _ (by omega) hu).fee).trans (H.drift l (by omega) hu)))


end Hubbard.Compass
