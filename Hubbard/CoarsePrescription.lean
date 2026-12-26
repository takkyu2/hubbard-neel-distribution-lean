module

public import Hubbard.RootBell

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

variable {N : Mask A B₁ o M₁}


def Authorized (N : Mask A B₁ o M₁) (p : Plane) (R : Space (Site L)) :=
  ∀ sh ∈ A.highBook, sh ∉ M₁ → bell A o N.root p sh R < 3/4

theorem Authorized.clear (h : Authorized N p R) (g : Calibrated A L) :
    Clear (arena o A.D) (covered A o (lowList A M₁)) (highList A M₁) (tile A o)
      Prod.fst A.fine A.top A.child A.F A.C A.radius R := by
  intro y hy j hj hj' hw
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨t,ht,he⟩ := in_tile g.geom (hj'.trans g.geom.child.le) hm
  have hf := (in_sheet.mp ht).1
  have hh := sheet_book (g.geom.fifth.trans hj) hj' ht
  have h₀ : t ∉ M₁ := by
    intro hl
    rcases le_or_gt t.1 A.fine with h₁|h₁
    · exact hn (mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨hl,h₁⟩,he⟩)
    have h₂ := hw t ((mem_traceAt t).mpr ⟨mem_filter.mpr ⟨hl,h₁⟩,he⟩)
    exact h₂.ne hf.symm
  subst j
  exact ⟨_,near_points he,(g.read (g.geom.first_cut.trans (g.geom.fifth.trans hj)) hj'
    (h t hh h₀)).1⟩

theorem Mask.root_tile (N : Mask A B₁ o M₁) (g : Geometry A L) :
    ∃ t ∈ A.highBook, t ∉ M₁ ∧ t.1 = A.top ∧ N.root ∈ tile A o t := by
  obtain ⟨t,ht,he⟩ := in_tile g g.child.le N.root_in
  exact ⟨t,sheet_book (g.fifth.trans g.last) le_rfl ht,fun h => N.root_safe h he,
    (in_sheet.mp ht).1,he⟩

theorem Authorized.light (h : Authorized N p R) (g : Calibrated A L)
    (hf : Funded A L B₁) (hp : p ∈ A.F) :
    ∃ a, Light A B₁ R p a N.Z N.core := by
  obtain ⟨t,ht,hm,he,hy⟩ := N.root_tile g.geom
  have hh := (g.read (g.geom.top.trans he.ge) he.le (h _ ht hm)).2 he hy
  exact ⟨_,hf,hp,N.canopy.light hf.band hp (h.clear g) hh hf.root hf.grid
    (hf.drift.trans hf.budget)⟩

def Enumerated (A : Stage) (o : Site L) (M : Finset Label) (R : Space (Site L)) :=
  ∀ t ∈ A.highBook, t ∉ M → R ∉ lost A o t

theorem Enumerated.prescribe (h : Enumerated A o M₁ R) (g : Calibrated A L)
    (N : Mask A B₁ o M₁) :
    ∃ p ∈ A.F, ∀ t ∈ A.highBook, t ∉ M₁ → bell A o N.root p t R = 0 := by
  obtain ⟨t,ht,hm,he,hy⟩ := N.root_tile g.geom
  have hl := g.geom.top.trans he.ge
  have hv := (g.good hl he.le (h t ht hm)).long _ ((near_points hy).mono
    (show edge t ≤ 8*edge t by omega))
  have hb := g.cushion _ hl he.le
  have hu := dir_unit (hb.pos.trans_le (hb.length.trans hv))
  rw [he] at hu
  obtain ⟨p,hp,hc⟩ := g.ample _ hu
  exact ⟨p,hp,fun s hs hs' => bell_off (h s hs hs') fun _ _ => hc⟩

end Hubbard.Compass
