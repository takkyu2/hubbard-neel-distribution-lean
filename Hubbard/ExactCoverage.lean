module

public import Hubbard.ActualRetention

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

variable {N : Mask A B₁ (O i₀) M₁} {Y : Finset (Site L)}


def flawed (A : Stage) (o : Site L) (R : Space (Site L)) :=
  Counts.failed A.allBook (lost A o) R

def upper (A : Stage) (U : Finset Label) := U ∩ A.highBook

def damage (A : Stage) (O : ι → Site L) (i₀ : ι) (R : Space (Site L)) :=
  arena (O i₀) A.D ∩ affected (A.damaged O) R i₀

def usable (A : Stage) (O : ι → Site L) (i₀ : ι) (N : Mask A B₁ (O i₀) M₁)
    (R : Space (Site L)) :=
  N.Z \ (covered A (O i₀) (flawed A (O i₀) R) ∪ damage A O i₀ R)

theorem full_list (g : Geometry A L) (o : Site L) (R : Space (Site L)) :
    Enumerated A o (upper A (flawed A o R)) R := by
  intro t ht he hl
  exact he (mem_inter.mpr ⟨mem_filter.mpr ⟨book_cut g ht,hl⟩,ht⟩)

theorem clean_site (hy : y₀ ∉ covered A o (flawed A o R))
    (ht : sh ∈ A.allBook) (he : y₀ ∈ tile A o sh) : R ∉ lost A o sh := by
  intro hr
  exact hy (mem_biUnion.mpr ⟨sh,mem_filter.mpr ⟨ht,hr⟩,he⟩)

theorem usable_good (hy : y₀ ∈ usable A O i₀ N R) :
    y₀ ∈ N.Z ∧ y₀ ∉ covered A (O i₀) (flawed A (O i₀) R) ∧
      R ∉ A.damaged O (i₀,y₀) := by
  obtain ⟨hz,hn⟩ := Finset.mem_sdiff.mp hy
  exact ⟨hz,fun h => hn (mem_union.mpr (.inl h)),fun h => hn (mem_union.mpr
    (.inr (mem_inter.mpr ⟨N.in_arena hz,(mem_affected _ _).mpr h⟩)))⟩

theorem usable_chain (g : RangeFit A L) (hy : y₀ ∈ usable A O i₀ N R) :
    A.steps R A.bridge A.fine y₀ := by
  obtain ⟨hz,hn,hr⟩ := usable_good hy
  intro j hj hk
  have hi := g.cal.geom
  have hm := hk.trans hi.last
  rcases lt_or_ge j A.middle with h|h
  · exact g.short_ok (N.in_arena hz) (Flux.Near.refl _ _) (fun he => hr (.inr he)) hj h
  obtain ⟨t,ht,hu⟩ := in_tile hi (hm.trans hi.child.le) (N.in_arena hz)
  exact g.cal.at_cell ((hi.order.trans hi.second).trans hj) hm ht hu
    (clean_site hn (sheet_book h hm ht) hu)

theorem area_spent [DecidableEq X] (Q Y U V : Finset X) :
    (Q \ (Y \ (U ∪ V))).card ≤ (Q \ Y).card + (U.card + V.card) := by
  refine (card_le_card (t:=(Q \ Y) ∪ (U ∪ V)) ?_).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le ..) _))
  intro i hi
  simp only [Finset.mem_sdiff,mem_union] at hi ⊢
  tauto

theorem usable_dense (g : RangeFit A L) (hM : M₁ ⊆ flawed A (O i₀) R)
    (ha : ((arena (O i₀) A.D \ N.Z).card:ℝ) +
      ((bill (flawed A (O i₀) R):ℝ)*(2:ℝ)^A.top + (damage A O i₀ R).card) ≤
        B₁.η*(A.D:ℝ)^2) :
    DenseSet A B₁ R (O i₀) N.Z N.core (usable A O i₀ N R) := by
  refine ⟨sdiff_subset,?_,?_,?_,fun _ hy => usable_chain g hy⟩
  · intro y hy
    obtain ⟨hz,hn,_⟩ := usable_good hy
    refine Finset.mem_sdiff.mpr ⟨hz,fun he => hn ?_⟩
    obtain ⟨t,ht,hu⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨t,hM (mem_filter.mp ht).1,hu⟩
  · have hb := covered_area g.cal.geom
      (show flawed A (O i₀) R ⊆ A.allBook from filter_subset ..) (O i₀)
    apply le_trans _ ha
    exact_mod_cast (area_spent _ N.Z _ _).trans (Nat.add_le_add le_rfl (Nat.add_le_add hb le_rfl))
  intro y hy
  obtain ⟨hz,_,he⟩ := usable_good hy
  exact g.clear (N.in_arena hz) (Flux.Near.refl _ _) he

end Hubbard.Compass
