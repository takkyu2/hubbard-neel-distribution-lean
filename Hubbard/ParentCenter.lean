module

public import Hubbard.CanopyCenter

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



/-- Two possible angular tests at a parent. -/
structure Quiet (T : Rule) (q : Plane) (C : ℝ) (R : Space (Site L)) (s : ℕ) (o : Site L) :
    Prop where
  osc : ∀ y, Flux.Near (8*s) o y → ∀ z, Flux.Near (8*s) o z →
    ‖coarse q C R (2*T.mesh) s y - coarse q C R (2*T.mesh) s z‖ ≤ T.osc
  switch : ∀ y, Flux.Near (8*s) o y →
    ‖coarse q C R (2*T.mesh) s y - coarse q C R T.mesh s y‖ ≤ T.osc

def Pass (T : Rule) (F₀ : Finset Plane) (p : Plane) (C h : ℝ) (R : Space (Site L))
    (s : ℕ) (o : Site L) :=
  ∀ q ∈ F₀, ‖p.a-q.a‖ ≤ h/4 → Quiet T q C R s o

structure Promotion (L : ℕ) (T U : Rule) (s l : ℕ) (C m h σ δ ρ η : ℝ) : Prop where
  pos : 0 < (2*T.mesh)^98
  order : (2*T.mesh)^98 ≤ s
  size : s ≤ L+3
  level : 2^l ≤ s
  mesh : Matches U T
  nonneg : 0 ≤ C
  fraction : 0 ≤ η
  small : η < 1
  pres : Precision m h σ δ
  improve : 51*σ/m ≤ h/32
  lower : m ≤ ρ
  raw : 6*((((2*T.mesh:ℕ):ℝ))^98)/s+3*η ≤ δ
  repeatCost : 8*C*((2:ℕ)^l:ℕ)/s ≤ η
  smallOsc : T.osc ≤ η
  room : 8*C*η+4*η ≤ δ
  long : T.base ≤ ρ-34*σ
  reward : (1-m/8)*σ ≤ T.tol
  spread : 4*T.tol + 2*T.osc ≤ T.diam



/-- Deterministic input on the surviving mesh origins of a fixed
translated parent window. The centering mechanism depends on U. -/
structure LocalInput (T U : Rule) (R : Space (Site L)) (p : Plane) (C : ℝ)
    (s l : ℕ) (o : Site L) (a : Vector) (h σ ρ η : ℝ) (B : Finset (Site L)) : Prop where
  keep : Keep (points o s) B η
  long : ∀ z ∈ B, ρ ≤ mag (sample R ((2*T.mesh)^98) z)
  near : ∀ z ∈ B, ‖point R ((2*T.mesh)^98) z-p.a‖ ≤ h/64
  tight : ∀ z ∈ B, ‖lift p (point R ((2*T.mesh)^98) z)-a‖ ≤ σ
  pixel : ∀ q, ‖p.a-q.a‖ ≤ h/4 → ∀ z ∈ B,
    ‖Compass.pixel q C R (2*T.mesh) z-lift q (point R ((2*T.mesh)^98) z)‖ ≤ η
  seed : U.seed = true → ∀ z ∈ B, ‖lift p (point R ((2*T.mesh)^98) z)-a‖ ≤ η
  top : U.seed = false → ∀ z ∈ B, ‖coarse p C R (2*U.mesh) (2^l) z-a‖ ≤ η

theorem LocalInput.observe (H : LocalInput T U R p C s l o a h σ ρ η B)
    (c : Promotion L T U s l C m h σ δ ρ η) :
    Observation R p B o a (2*T.mesh) s m h σ δ η ρ C :=
  ⟨c.pos,c.order,c.size,c.nonneg,c.pres,H.keep,c.raw,c.lower,H.long,
    fun i hi => (H.near i hi).trans (by linarith only [c.pres.size]),H.tight⟩

theorem LocalInput.pole (H : LocalInput T U R p C s l o a h σ ρ η B)
    (c : Promotion L T U s l C m h σ δ ρ η) :
    ‖point R s o-p.a‖ ≤ h/16 := by
  obtain ⟨i,hi⟩ := H.keep.some
  exact (two_norm (((H.observe c).close hi).trans c.improve)
    (H.near _ hi)).trans (by linarith only [c.pres.size])



theorem LocalInput.center (H : LocalInput T U R p C s l o a h σ ρ η B)
    (c : Promotion L T U s l C m h σ δ ρ η)
    (hy : Flux.Near (8*s) z₀ o) (hq : Quiet T p C R s z₀) :
    ‖coarse p C R (2*T.mesh) s o-a‖ ≤ 4*C*η+3*η := by
  cases ht : U.seed
  · have hw : ‖coarse p C R (2*T.mesh) s o-coarse p C R (2*U.mesh) s o‖ ≤ η := by
      rcases c.mesh with he|he
      · rw [he,sub_self,norm_zero]
        exact c.fraction
      have h₀ := hq.switch o hy
      rw [← he]
      exact h₀.trans c.smallOsc
    have hl : 0 < 2^l := by positivity
    have hx := (coarse_blur p c.nonneg R (2*U.mesh) o hl c.level c.size).trans c.repeatCost
    have hb := H.keep.to_const (F:=coarse p C R (2*U.mesh) (2^l))
      (fun i _ => coarse_norm p c.nonneg R _ i hl (c.level.trans c.size)) (H.top ht)
    exact (two_norm hw (two_norm hx hb)).trans_eq (by ring)
  have hp : ‖p.a-p.a‖ ≤ h/4 := by rw [sub_self,norm_zero];linarith only [c.pres.size]
  have hd := H.keep.to_const (F:=Compass.pixel p C R (2*T.mesh))
    (fun _ _ => pixel_norm p c.nonneg _ _ _)
    (fun i hi => two_norm (H.pixel p hp _ hi) (H.seed ht _ hi))
  exact hd.trans (by linarith only [c.fraction])



theorem LocalInput.contract (H : LocalInput T U R p C s l o a h σ ρ η B)
    (c : Promotion L T U s l C m h σ δ ρ η)
    (hy : Flux.Near (8*s) z₀ o) (hq : Quiet T p C R s z₀)
    (hh : ‖p.a-q.a‖ ≤ h/4) :
    ‖lift q (point R s o)-coarse q C R (2*T.mesh) s o‖ ≤ T.tol := by
  have hp : ‖p.a-p.a‖ ≤ h/4 := by rw [sub_self,norm_zero];linarith only [c.pres.size]
  exact le_trans ((H.observe c).contract hh (H.pixel p hp) (H.pixel q hh)
    (H.center c hy hq) (by linarith only [c.room])) c.reward


end Hubbard.Compass
