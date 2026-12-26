module

public import Hubbard.WidePartition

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


def logEdge (j : ℕ) : ℝ := log ((2^j:ℕ):ℝ)
def reach (A : Stage) (j : ℕ) := 1+2*side A.n+2^j

def scopes (A : Stage) (O : ι → Site L) (j : ℕ) (z : ι × Site L) :=
  (layer A.wide ι j).filter fun t =>
    t.1 = z.1 ∧ Flux.Near (reach A j) z.2 (whereAt A.wide O t)

def lens (A : Stage) (O : ι → Site L) (j : ℕ) :
    Watch (Space (Site L)) (ι × Site L) :=
  ⟨ι × Label,layer A.wide ι j,fun t => A.loss j (whereAt A.wide O t),
   scopes A O j,logEdge j,packing⟩

def Stage.tiny (A : Stage) := Icc A.bottom A.bridge
def Stage.short (A : Stage) := Ico A.bridge A.middle

def Stage.exception (A : Stage) (O : ι → Site L) :=
  Watch.exceptional (lens A O) A.tiny A.short A.x
def Stage.damaged (A : Stage) (O : ι → Site L) (z : ι × Site L) :=
  Watch.spoiled (lens A O) A.tiny z ∪ A.exception O z

/-- Extend the small partitions at the outside boundary. -/
structure RangeFit (A : Stage) (L : ℕ) : Prop where
  cal : Calibrated A L
  space : 128*A.D ≤ L+3

theorem RangeFit.wide (g : RangeFit A L) : 64*A.wide.D ≤ L+3 := by
  rw [A.wide_D]
  have := g.space
  omega

theorem RangeFit.on_site (g : RangeFit A L) (O : ι → Site L)
    (hj : j ≤ A.top) (hy : y₀ ∈ arena (O i₀) A.D)
    (hn : Flux.Near 1 y₀ z₀) (hw : Flux.Near (2*side A.n) z₀ o) :
    ∃ t ∈ scopes A O j (i₀,z₀), o ∈ points (whereAt A.wide O t) (2^j) := by
  have hh := hj.trans g.cal.geom.child.le
  obtain ⟨t,ht,he⟩ := square_cover g.wide (hh.trans (Nat.le_succ _))
    (in_wide g.cal.geom hy (hn.add hw))
  change o ∈ points (whereAt A.wide O (i₀,t)) (edge t) at he
  have hl : (i₀,t) ∈ layer A.wide ι j := in_layer.mpr ht
  rw [show edge t = 2^j from edge_layer hl] at he
  refine ⟨(i₀,t),mem_filter.mpr ⟨hl,rfl,?_⟩,he⟩
  exact (hw.add (near_points he).symm).mono (by unfold reach;omega)

theorem RangeFit.recover (g : RangeFit A L) (hl : A.bottom ≤ j) (hh : j ≤ A.top)
    (hy : y₀ ∈ arena (O i₀) A.D) (hz : Flux.Near 1 y₀ z₀)
    (hw : Flux.Near (2*side A.n) z₀ o)
    (hn : ∀ t ∈ scopes A O j (i₀,z₀), R ∉ A.loss j (whereAt A.wide O t)) :
    A.cloud R j o := by
  obtain ⟨t,ht,he⟩ := g.on_site O hh hy hz hw
  exact ⟨_,near_points he,g.cal.good hl hh (hn t ht)⟩

theorem RangeFit.clear (g : RangeFit A L) (hy : y₀ ∈ arena (O i₀) A.D)
    (hz : Flux.Near 1 y₀ z₀) (hn : R ∉ A.damaged O (i₀,z₀)) :
    A.smallClear R z₀ := by
  have hi := g.cal.geom
  intro z hw j hj hk
  apply g.recover hj (hk.trans (hi.mid.trans hi.last)) hy hz hw
  intro t ht
  exact Watch.no_hit (S:=lens A O) (R:=A.tiny) (j:=(i₀,z₀)) (r:=R)
    (fun he => hn (.inl he)) (show j ∈ A.tiny from mem_Icc.mpr ⟨hj,hk⟩) ht

theorem RangeFit.short_ok (g : RangeFit A L) (hy : y₀ ∈ arena (O i₀) A.D)
    (hz : Flux.Near 1 y₀ z₀) (hn : R ∉ A.exception O (i₀,z₀))
    (hj : A.bridge ≤ j) (hk : j < A.middle) : A.cloud R j y₀ := by
  have hi := g.cal.geom
  have h₁ := (hi.order.trans hi.second).trans hj
  have h₂ := hk.le.trans (hi.fourth.trans (hi.fifth.trans hi.last))
  have ht : 1 ≤ side A.n := one_le_pow₀ hi.large.one
  apply g.recover h₁ h₂ hy hz (hz.symm.mono (by omega))
  intro t h
  exact Watch.no_short_hit (S:=lens A O) hn
    (show j ∈ A.short from mem_Ico.mpr ⟨hj,hk⟩) h

theorem RangeFit.sparse (g : RangeFit A L) (hy : y₀ ∈ arena (O i₀) A.D)
    (hn : R ∉ A.exception O (i₀,y₀)) : A.sparse R y₀ := by
  have hi := g.cal.geom
  intro j hj hk
  have hm := hk.trans (hi.mid.trans hi.last)
  let E := fun t => A.loss j (whereAt A.wide O t)
  let V := Counts.failed (scopes A O j (i₀,y₀)) E R
  refine ⟨V.image (whereAt A.wide O),?_,?_⟩
  · have h := Watch.no_excess (S:=lens A O) hn (show j ∈ A.tiny from mem_Icc.mpr ⟨hj,hk⟩)
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le)
      (exp_pos _).le).trans h
  intro y hp
  simp only [not_imp] at hp
  obtain ⟨t,ht,he⟩ := g.on_site O hm hy (Flux.Near.refl _ _) hp.1
  refine ⟨_,mem_image_of_mem _ (show t ∈ V from mem_filter.mpr ⟨ht,?_⟩),he⟩
  by_contra hx
  exact hp.2 ⟨_,near_points he,g.cal.good hj hm hx⟩

end Hubbard.Compass
