module

public import Hubbard.DeterministicChoice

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

variable {A₀ Q : Finset (Site L)} {r₁ r₂ : ℕ}



/-- The working box is exactly tiled at every smaller dyadic width. -/
def arena (o : Site L) (s : ℕ) := points (retreat o (32*s)) (64*s)

theorem in_arena (hs : 0 < s) (hy : Flux.Near (30*s) o y₀) :
    y₀ ∈ arena o s := by
  have h₀ : walk (retreat o (32*s)) (2*s,2*s) = retreat o (30*s) := by
    ext <;> simp [walk,retreat,LocalTurn.Tile.node] <;> ring
  have h := hy.cover
  rw [hood,← h₀] at h
  exact walk_shift _ _ (by dsimp;omega) h

theorem arena_close (h : y₀ ∈ arena o s) : Flux.Near (32*s) o y₀ :=
  in_hood.mp (points_mono _ (by omega : 64*s ≤ 2*(32*s)+1) h)

def ray (b : Bool) : Signal.Index := if b then (1,0) else (0,1)

theorem ray_mul (b : Bool) (k : ℕ) :
    k • ray b = if b then (k,0) else (0,k) := by
  cases b <;> simp [ray,Prod.smul_mk]

theorem ray_short (b : Bool) : (ray b).1 ≤ 1 ∧ (ray b).2 ≤ 1 := by
  cases b <;> simp [ray]

theorem ray_fit (hs : 0 < s) (hy : Flux.Near (8*s) o y₀) (b : Bool) (hi : k ≤ s) :
    points (walk y₀ (k • ray b)) s ⊆ arena o s := by
  have hv : k • ray b ∈ Signal.grid (s+1) := by
    rw [ray_mul, in_grid]
    cases b <;> simp <;> omega
  intro z hz
  exact in_arena hs (((hy.add (near_shift y₀ hv)).add (near_points hz)).mono (by omega))



def axisCost (b : Bool) (z : Site L) (s n k : ℕ) (G : ℕ → Site L → ℝ) :=
  (s:ℝ)*(Signal.block (walk z (k • ray b)) s (G (2*n)) - Signal.block z s (G (2*n)))

def meshCost (z : Site L) (s n : ℕ) (G : ℕ → Site L → ℝ) :=
  (s:ℝ)*(Signal.block z s (G (2*n)) - Signal.block z s (G n))

structure Menu (o : Site L) (n s : ℕ) (M : Finset (Flux.Probe (arena o s) n s)) : Prop where
  size : M.card ≤ 6*(16*s+1)^2*(s+1)
  flip : ∀ P ∈ M, P.reverse ∈ M
  move : ∀ z, Flux.Near (8*s) o z → ∀ b k, k ≤ s → ∃ P ∈ M, ∀ G, P.value G = axisCost b z s n k G
  level : ∀ z, Flux.Near (8*s) o z → ∃ P ∈ M, ∀ G, P.value G = meshCost z s n G

theorem undo (P : Flux.Probe Q n s) : P.reverse.reverse = P := by
  cases P
  simp [Flux.Probe.reverse]

theorem offer (o : Site L) (n : ℕ) (hs : 0 < s) :
    ∃ M, Menu o n s M := by
  let X := ↥(hood o (8*s))
  have hm : ∀ z : X, ∀ b, ∀ k : Fin (s+1), ∃ P : Flux.Probe (arena o s) n s,
      ∀ G, P.value G = axisCost b z.val s n k.val G := by
    intro z b k
    have hk := Nat.le_of_lt_succ k.isLt
    exact moving_probe (fun i hi => ray_fit hs (in_hood.mp z.property) b (hi.trans hk)) hs hk
      (ray_short b) (meshAt_between n true)
  have hf : ∀ z : X, ∃ P : Flux.Probe (arena o s) n s,
      ∀ G, P.value G = meshCost z.val s n G := by
    intro z
    have hy := in_hood.mp z.property
    exact fixed_probe (fun _ hx => in_arena hs ((hy.add (near_points hx)).mono (by omega))) hs
      (Weave.reflexive n) (meshAt_between n true)
  choose move hmove using hm
  choose stay hstay using hf
  let P := univ.image (fun u : X × Bool × Fin (s+1) => move u.1 u.2.1 u.2.2)
  let Q := univ.image stay
  let W := P ∪ Q
  refine ⟨W ∪ W.image Flux.Probe.reverse,?_,?_,?_,?_⟩



  · have hc : Fintype.card X ≤ (16*s+1)^2 := by
      rw [show Fintype.card X = (hood o (8*s)).card from Fintype.card_coe _,
        show 16*s+1 = 2*(8*s)+1 by omega]
      exact hood_card o _
    have hp : P.card ≤ Fintype.card X*(2*(s+1)) := by
      apply card_image_le.trans
      simp
    have hq : Q.card ≤ Fintype.card X := card_image_le.trans_eq card_univ
    have hw := (card_union_le P Q).trans (Nat.add_le_add hp hq)
    refine (card_union_le ..).trans ((Nat.add_le_add hw (card_image_le.trans hw)).trans ?_)
    nlinarith [Nat.mul_le_mul_right s hc]
  · intro u hu
    rcases mem_union.mp hu with hu|hu
    · exact mem_union.mpr (.inr (mem_image_of_mem _ hu))
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [undo]
    exact mem_union.mpr (.inl hv)
  · intro z hz b k hk
    let x : X := ⟨z,in_hood.mpr hz⟩
    let i : Fin (s+1) := ⟨k,by omega⟩
    refine ⟨move x b i,mem_union.mpr (.inl (mem_union.mpr (.inl ?_))),hmove x b i⟩
    exact mem_image.mpr ⟨(x,b,i),mem_univ _,rfl⟩
  intro z hz
  let x : X := ⟨z,in_hood.mpr hz⟩
  exact ⟨stay x,mem_union.mpr (.inl (mem_union.mpr (.inr
    (mem_image_of_mem _ (mem_univ x))))),hstay x⟩


end Hubbard.Compass
