module

public import Hubbard.RepairMean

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
open XY hiding single energy term
variable {L s D n k j l K H : ℕ} {o y₀ z₀ i : Site L} {C A : ℝ} {R R' : Space (Site L)}
open Signal
variable {F : Site L → E} {t₀ : Signal.Index}

variable {B J₀ : Finset (Site L)} {ρ ζ α β ξ : ℝ}



/-- Geometry, retained fraction, boundary losses and calibration for
one large window. The set B consists of possible mesh origins. -/
structure Observation (R : Space (Site L)) (p : Plane) (B : Finset (Site L))
    (o : Site L) (a : Vector) (j s : ℕ) (m h σ δ ε ρ C : ℝ) : Prop where
  pos : 0 < j^98
  order : j^98 ≤ s
  fit : s ≤ L+3
  nonneg : 0 ≤ C
  prec : Precision m h σ δ
  keep : Keep (points o s) B ε
  bound : 6*((j:ℝ)^98)/s+3*ε ≤ δ
  weight : m ≤ ρ
  long : ∀ i ∈ B, ρ ≤ mag (sample R (j^98) i)
  near : ∀ i ∈ B, ‖dir (sample R (j^98) i)-p.a‖ ≤ h/2
  tight : ∀ i ∈ B, ‖lift p (dir (sample R (j^98) i))-a‖ ≤ σ

def copy (R : Space (Site L)) (k : ℕ) (B : Finset (Site L)) (i₀ i : Site L) :=
  sample R k (replaceAt B i₀ i)

theorem Observation.recovery (H : Observation R p B o a j s m h σ δ ε ρ C)
    (hi : i ∈ B) :
    ‖sample R s o - mean (points o s) (copy R (j^98) B i)‖ ≤ δ := by
  have hf := H.keep.repair hi (F:=sample R (j^98)) (b:=3/2)
    (fun x _ => sample_norm R x H.pos (H.order.trans H.fit))
  refine (two_norm (sample_blur R o H.pos H.order H.fit) hf).trans ?_
  rw [Nat.cast_pow]
  linarith only [H.bound]



theorem Observation.population (H : Observation R p B o a j s m h σ δ ε ρ C)
    (hi : i ∈ B) :
    Population (points o s) p a (dir ∘ copy R (j^98) B i)
      (mag ∘ copy R (j^98) B i) (sample R s o) m h σ δ := by
  have hf (u : Site L) : m ≤ mag (copy R (j^98) B i u) :=
    H.weight.trans (H.long _ (replace_mem hi _))
  refine ⟨H.prec,⟨H.keep.live,fun x _ => dir_unit (H.prec.pos.trans_le (hf x)),
    fun x _ => H.near _ (replace_mem hi x),fun x _ => H.tight _ (replace_mem hi x)⟩,
    fun x _ => hf x,mean_upper H.keep.live ?_,?_⟩
  · exact fun x _ => (sample_mag R _ H.pos (H.order.trans H.fit)).trans (by norm_num)
  simpa only [blend,Function.comp_apply,mag_dir] using H.recovery hi

theorem Observation.length (H : Observation R p B o a j s m h σ δ ε ρ C) :
    ρ-34*σ ≤ mag (sample R s o) := by
  obtain ⟨i,hi⟩ := H.keep.some
  exact le_trans (sub_le_sub (mean_lower H.keep.live
    (w₀:=mag ∘ copy R (j^98) B i) (fun x _ => H.long _ (replace_mem hi x))) le_rfl)
    (H.population hi).rough.1

theorem Observation.close (H : Observation R p B o a j s m h σ δ ε ρ C)
    (hi : i ∈ B) : ‖dir (sample R s o)-dir (sample R (j^98) i)‖ ≤ 51*σ/m := by
  simpa only [Function.comp_apply,copy,replaceAt,ite_eq_left hi] using
    (H.population hi).rough.2 i (H.keep.sub hi)



theorem Observation.coarsen (H : Observation R p B o a j s m h σ δ ε ρ C)
    (hi : i ∈ B) (hq : ∀ z ∈ B,
      ‖pixel q C R j z-lift q (dir (sample R (j^98) z))‖ ≤ η) :
    ‖mean (points o s) (fun x => lift q (dir (copy R (j^98) B i x))) -
      coarse q C R j s o‖ ≤ 4*C*ε+η := by
  rw [norm_sub_rev]
  exact (H.keep.compare hi (F:=pixel q C R j)
    (G:=fun z => lift q (dir (sample R (j^98) z))) (fun i _ => pixel_norm _ H.nonneg _ _ _)
    hq).trans_eq (by ring)

theorem Observation.contract (H : Observation R p B o a j s m h σ δ ε ρ C)
    (hq : ‖p.a-q.a‖ ≤ h/4)
    (hp : ∀ z ∈ B, ‖pixel p C R j z-lift p (dir (sample R (j^98) z))‖ ≤ η)
    (hp' : ∀ z ∈ B, ‖pixel q C R j z-lift q (dir (sample R (j^98) z))‖ ≤ η)
    (hc : ‖coarse p C R j s o-a‖ ≤ ζ) (he : 4*C*ε+η+ζ ≤ δ) :
    ‖lift q (dir (sample R s o))-coarse q C R j s o‖ ≤ (1-m/8)*σ := by
  obtain ⟨i,hi⟩ := H.keep.some
  exact (H.population hi).contract hq ((two_norm (H.coarsen hi hp) hc).trans he)
    ((H.coarsen hi hp').trans (by linarith only [he,hc,norm_nonneg (coarse p C R j s o-a)]))


end Hubbard.Compass
