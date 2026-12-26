module

public import Hubbard.SafeOrigins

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



/-- The density assumption is on the entire working square. It pays
for *all* translates without counting their number. -/
structure DenseSet (A : Stage) (B₁ : Allowance) (R : Space (Site L)) (o : Site L)
    (Z G U : Finset (Site L)) : Prop where
  sub : U ⊆ Z
  upper : U ⊆ G
  small : ((arena o A.D \ U).card:ℝ) ≤ B₁.η * (A.D:ℝ)^2
  full : ∀ z ∈ U, A.smallClear R z
  tube : ∀ z ∈ U, A.steps R A.bridge A.fine z

variable {V₀ : Finset (Site L)}

theorem DenseSet.keep (H : DenseSet A B₁ R o Z G V₀)
    (hf : Funded A L B₁) (hy : Flux.Near (8*A.D) o y₀) :
    Keep (points y₀ A.D) (points y₀ A.D ∩ V₀) B₁.η := by
  have hi := hf.promo.pos.trans_le hf.promo.order
  refine ⟨live _ hi hf.geom.width,inter_subset_left,?_,hf.promo.small⟩
  have hh : points y₀ A.D \ (points y₀ A.D ∩ V₀) ⊆ arena o A.D \ V₀ := by
    intro z hz
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨in_arena hi ((hy.add (near_points ht)).mono (by omega)),
      fun he => hn (mem_inter.mpr ⟨ht,he⟩)⟩
  rw [nodes_card _ hf.geom.width,Nat.cast_pow]
  convert (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hh)).trans H.small using 1
  congr 2
  ext
  simp only [Finset.mem_sdiff]



theorem Light.ready (H : Light A B₁ R p a Z G) (hd : DenseSet A B₁ R o Z G V₀) :
    Ready A.target (A.child A.top) R p A.C A.D A.top o a A.h B₁.σ B₁.ρ B₁.η := by
  intro y hy
  have hf := H.fund
  have hs (z) (hz : z ∈ points y A.D ∩ V₀) :=
    H.sampled (hd.sub (mem_inter.mp hz).2) (hd.tube z (mem_inter.mp hz).2)
      (hd.full z (mem_inter.mp hz).2)
  refine ⟨_,hd.keep hf hy,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    rw [show (2*A.target.mesh)^98 = 2^A.primary from hf.geom.high]
    exact hf.long.trans (hs z hz).long
  · intro z hz
    rw [show (2*A.target.mesh)^98 = 2^A.primary from hf.geom.high]
    exact (hs z hz).near.trans_eq (by rw [Stage.radius];ring)
  · intro z hz
    rw [show (2*A.target.mesh)^98 = 2^A.primary from hf.geom.high]
    exact (hs z hz).angle.trans hf.input
  · intro q hq z hz
    have hv := (mem_inter.mp hz).2
    exact H.read hq (hd.sub hv) (hd.tube z hv) (hd.full z hv)
  · intro he z hz
    rw [show (2*A.target.mesh)^98 = 2^A.primary from hf.geom.high]
    exact (hs z hz).angle.trans (hf.seed he)
  intro he z hz
  have hu := H.lit.center z (hd.upper (mem_inter.mp hz).2)
  simpa only [pin,mark,he,Bool.false_eq_true,ite_false] using hu.trans hf.center



def palette (A : Stage) : Finset Plane := A.F ∪ A.F.image turn

theorem palette_card (A : Stage) : (palette A).card ≤ 2*A.F.card :=
  (card_union_le ..).trans ((Nat.add_le_add le_rfl card_image_le).trans_eq (by ring))

theorem Light.detect {O : Finset (Flux.Probe (arena o A.D) A.n A.D)}
    (H : Light A B₁ R p a Z G) (hd : DenseSet A B₁ R o Z G V₀)
    (hm : Menu o A.n A.D O) (hg : ¬A.output R o) :
    ∃ q ∈ palette A, ‖p.a-q.a‖ ≤ A.h/4 ∧
      ∃ P ∈ O, (A.D:ℝ)*(A.target.osc/128) < P.value (chart q A.C R) := by
  obtain ⟨q,hq,he,v,hv,hi⟩ :=
    (H.ready hd).probe H.fund.promo H.axis H.fund.osc hm hg
  rcases hv with rfl|rfl
  · exact ⟨v,mem_union.mpr (.inl hq),he,hi⟩
  exact ⟨turn q,mem_union.mpr (.inr (mem_image_of_mem _ hq)),he,hi⟩


end Hubbard.Compass
