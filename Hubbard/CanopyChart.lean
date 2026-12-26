module

public import Hubbard.DyadicTower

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



/-- Conditions above the common fine level k. The patch is computed
from a prescribed list of failures; other entries must pass. -/
structure Canopy (A₀ B₀ J₀ : Finset (Site L)) (J : Finset ι)
    (D₂ : ι → Finset (Site L)) (rank : ι → ℕ) (q₁ : Site L → Y₁)
    (o : Site L) (k l b₀ n₀ : ℕ) : Prop where
  ordered : k ≤ l
  root : o ∈ eligible A₀ B₀ J D₂
  region : Flux.Patch A₀ B₀ J D₂ q₁ east north o b₀ n₀ J₀
  range : ∀ i ∈ J, k < rank i ∧ rank i ≤ l
  localize : ∀ i ∈ J, ∀ x ∈ D₂ i, ∀ y ∈ D₂ i, Flux.Near (2^rank i) x y
  together : ∀ x ∈ A₀, ∀ y ∈ A₀, q₁ x = q₁ y → Flux.Near (2^l) x y

def Clear (A₀ B₀ : Finset (Site L)) (J : Finset ι) (D₂ : ι → Finset (Site L))
    (rank : ι → ℕ) (k l : ℕ) (S : ℕ → Rule) (F₀ : Finset Plane) (C h : ℝ)
    (R : Space (Site L)) :=
  ∀ x ∈ A₀ \ B₀, ∀ i, k ≤ i → i ≤ l → (∀ j ∈ traceAt J D₂ x, i < rank j) →
    AtLevel S F₀ C h R i x

theorem Clear.clean (g : Clear A₀ B₀ J D₂ rank k l S F₀ C h R)
    (hx : o ∈ eligible A₀ B₀ J D₂) : Tower S F₀ C h R k l o := by
  obtain ⟨ht,hn⟩ := mem_untouched.mp hx
  exact fun i hi hi' => g o ht i hi hi' fun j hj => (hn ⟨j,hj⟩).elim



structure TopBand (L : ℕ) (S : ℕ → Rule) (φ : ℕ → ℝ) (h α ε : ℝ)
    (j₀ k l : ℕ) : Prop where
  band : Band L S φ h α j₀ l
  low : j₀ ≤ k
  swift : ∀ i, k ≤ i → i ≤ l → fee (S i) ≤ ε
  cheap : ∀ i, k ≤ i → i ≤ l → credit S φ α i-credit S φ α k ≤ ε

def patchCost (b₀ n₀ : ℕ) (ε : ℝ) := (5+4*↑(b₀+n₀+b₀))*ε

theorem Canopy.cross (H : Canopy A₀ B₀ Z J D₂ rank q₁ o k l b₀ n₀)
    (hb : TopBand L S φ h α ε j₀ k l) (hp : p ∈ F₀)
    (g : Clear A₀ B₀ J D₂ rank k l S F₀ C h R)
    (hx : y₀ ∈ A₀ \ B₀) (hy : z₀ ∈ A₀ \ B₀)
    (he : Flux.region J D₂ q₁ y₀ = Flux.region J D₂ q₁ z₀) :
    Link p h (pin S p C R k y₀) (pin S p C R k z₀) (3*ε) := by
  obtain ⟨a,ha,ha',hn,h₁,h₂⟩ := shared_level H.ordered H.range H.localize he
    (H.together _ (sdiff_subset hx) _ (sdiff_subset hy))
  have hx' : Tower S F₀ C h R k a y₀ := fun i hi hi' =>
    g _ hx _ hi (hi'.trans ha') (fun j hj => lt_of_le_of_lt hi' (h₁ j hj))
  have hy' : Tower S F₀ C h R k a z₀ := fun i hi hi' =>
    g _ hy _ hi (hi'.trans ha') (fun j hj => lt_of_le_of_lt hi' (h₂ j hj))
  exact (hb.band.jump hp hb.low ha' ha hx' hy' hn).mono
    (by linarith only [hb.cheap _ ha ha',hb.swift _ ha ha'])



theorem Canopy.network (H : Canopy A₀ B₀ Z J D₂ rank q₁ o k l b₀ n₀)
    (hb : TopBand L S φ h α ε j₀ k l) (hp : p ∈ F₀)
    (g : Clear A₀ B₀ J D₂ rank k l S F₀ C h R)
    (hx : y₀ ∈ Z) :
    Link p h (pin S p C R l o) (pin S p C R k y₀) (patchCost b₀ n₀ ε) := by
  have hz := (mem_untouched.mp H.root).1
  have hl := H.ordered
  have hk := hb.swift _ le_rfl hl
  have ht := hb.band.sound k hb.low hl
  have hε := ht.fee.trans hk
  have he (u) (hu : u ∈ A₀ \ B₀) (v) (_hv : v ∈ A₀ \ B₀) (ha : beside east north u v) :
      Link p h (pin S p C R k u) (pin S p C R k v) ε := by
    have hf := g _ hu k le_rfl hl (fun j hj => (H.range j ((mem_traceAt _).mp hj).1).1)
    exact (hf.across ht hp ((near_beside ha).mono (by
      have : 0 < (2:ℕ)^k := by positivity
      omega))).mono hk
  have hm := patch_link H.region hz (pin S p C R k) he
    (fun _ hu _ hv => H.cross hb hp g hu hv) _ hx
  have hr := hb.band.climb hp hb.low le_rfl hl (g.clean H.root)
  refine (hr.symm.trans hm).mono ?_
  unfold patchCost
  linarith only [hε,hb.cheap _ hl le_rfl]


end Hubbard.Compass
