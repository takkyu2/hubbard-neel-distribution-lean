module

public import Hubbard.ParentCenter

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

variable {v₀ : ℕ} {ε₀ : ℝ}



/-- Every translate has a dense set of usable array origins. -/
def Ready (T U : Rule) (R : Space (Site L)) (p : Plane) (C : ℝ)
    (s l : ℕ) (o : Site L) (a : Vector) (h σ ρ η : ℝ) :=
  ∀ y, Flux.Near (8*s) o y → ∃ B, LocalInput T U R p C s l y a h σ ρ η B

theorem Ready.good (H : Ready T U R p C s l o a h σ ρ η)
    (c : Promotion L T U s l C m h σ δ ρ η) (hp : p ∈ F₀) (hw : Pass T F₀ p C h R s o) :
    Good T F₀ C (h/16) R s o := by
  have hs := c.pres.size
  have hq := hw p hp (by rw [sub_self,norm_zero];linarith)
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨B,hb⟩ := H y hy
    exact c.long.trans (hb.observe c).length
  · intro y hy z hz
    obtain ⟨B,hb⟩ := H y hy
    obtain ⟨A,hA⟩ := H z hz
    have h₀ : ‖p.a-p.a‖ ≤ h/4 := by rw [sub_self,norm_zero];linarith
    have hl := perturb_pair (hb.contract c hy hq h₀) (hq.osc _ hy _ hz)
      (hA.contract c hz hq h₀)
    obtain ⟨i,hi⟩ := hb.keep.some
    obtain ⟨j,hj⟩ := hA.keep.some
    have h₁ : Direction (point R s y) := dir_unit ((hb.observe c).population hi).pos
    have h₂ : Direction (point R s z) := dir_unit ((hA.observe c).population hj).pos
    have ht : h/16 ≤ 1/510 := by linarith only [c.pres.narrow]
    exact (lift_inverse ht h₁ h₂ (hb.pole c) (hA.pole c)).trans
      (by linarith only [hl,c.spread])
  intro _ q hq' y hy ha
  obtain ⟨B,hb⟩ := H y hy
  have ht : ‖p.a-q.a‖ ≤ h/4 :=
    (two_norm ((norm_sub_rev ..).le.trans (hb.pole c)) ha).trans (by linarith only [hs])
  have hv := hw q hq' ht
  refine ⟨?_,hv.osc,hv.switch⟩
  intro z hz
  obtain ⟨A,hA⟩ := H z hz
  exact hA.contract c hz hq ht



def slice (p : Plane) (C : ℝ) (R : Space (Site L)) (j s : ℕ) (o : Site L) :=
  Signal.block o s (Flux.chart p C R j)

theorem coarse_slice (p : Plane) (C : ℝ) (R : Space (Site L)) (j : ℕ)
    (o : Site L) (hl : s ≤ L+3) :
    coarse p C R j s o =
      assemble p (slice p C R j s o) (slice (turn p) C R j s o) := by
  simp only [coarse,pixel,slice,← mean_block o hl,mean,assemble_sum,assemble_scale,
    smul_eq_mul]

theorem coarse_diff (q : Plane) (C : ℝ) (R : Space (Site L)) (j k : ℕ) (y z : Site L)
    (hl : s ≤ L+3) (hu : ∀ p, p = q ∨ p = turn q →
      |slice p C R j s y-slice p C R k s z| ≤ b) :
    ‖coarse q C R j s y-coarse q C R k s z‖ ≤ 2*b := by
  rw [coarse_slice _ _ _ _ y hl,coarse_slice _ _ _ _ z hl,assemble_sub,two_mul]
  exact (assemble_bound ..).trans (add_le_add (hu q (.inl rfl)) (hu (turn q) (.inr rfl)))



/-- A scalar witness of excessive spatial variation or mesh sensitivity.
Only two transverse components per chart may be used. -/
def Discrepancy (T : Rule) (p : Plane) (C : ℝ) (R : Space (Site L)) (s : ℕ) (o : Site L) :=
  (∃ y, Flux.Near (8*s) o y ∧ ∃ z, Flux.Near (8*s) o z ∧
    T.osc/2 < |slice p C R (2*T.mesh) s y - slice p C R (2*T.mesh) s z|) ∨
  (∃ y, Flux.Near (8*s) o y ∧
    T.osc/2 < |slice p C R (2*T.mesh) s y - slice p C R T.mesh s y|)

theorem Quiet.of_scalar (hl : s ≤ L+3) (hr : ∀ p, p = q ∨ p = turn q →
    ¬Discrepancy T p C R s o) :
    Quiet T q C R s o := by
  constructor
  · intro y hy z hz
    refine (coarse_diff _ _ _ _ _ _ _ hl (b:=T.osc/2) ?_).trans_eq (by ring)
    exact fun p hp => le_of_not_gt fun he => hr p hp (.inl ⟨y,hy,z,hz,he⟩)
  intro y hy
  refine (coarse_diff _ _ _ _ _ _ _ hl (b:=T.osc/2) ?_).trans_eq (by ring)
  exact fun p hp => le_of_not_gt fun he => hr p hp (.inr ⟨y,hy,he⟩)

theorem Ready.alternative (H : Ready T U R p C s l o a h σ ρ η)
    (c : Promotion L T U s l C m h σ δ ρ η) (hp : p ∈ F₀)
    (hg : ¬Good T F₀ C (h/16) R s o) :
    ∃ q ∈ F₀, ‖p.a-q.a‖ ≤ h/4 ∧ ∃ v, (v = q ∨ v = turn q) ∧ Discrepancy T v C R s o := by
  by_contra! hn
  exact hg (H.good c hp (fun q hq hq' => Quiet.of_scalar c.size (hn q hq hq')))


end Hubbard.Compass
