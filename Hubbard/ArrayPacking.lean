module

public import Hubbard.ProbeEndpoints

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

variable {M₀ : Mesh} {X : Type} {W₀ : Finset X} {g₀ : X → Site L}
  {P₀ : Site L → Prop} {d₀ : ℕ}



def pairIndex (i : Net k) : Signal.Index := (i.1.val,i.2.val)

theorem pairIndex_mem (i : Net k) : pairIndex i ∈ Signal.grid (k+1) :=
  in_grid.mpr ⟨i.1.isLt,i.2.isLt⟩

theorem pairIndex_inj : Function.Injective (pairIndex (k:=k)) := by
  intro u v h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem mesh_scattered (o : Site L) (hl : M₀.width ≤ L+3) :
    Scattered univ (M₀.loc o) M₀.step := by
  intro u _ v _ huv
  have hd := tile_disjoint o (n:=M₀.m+1) (s:=M₀.step) hl
  change Disjoint (points (cellOrigin o M₀.step (pairIndex u)) M₀.step)
    (points (cellOrigin o M₀.step (pairIndex v)) M₀.step)
  exact @hd (pairIndex u) (pairIndex_mem u) (pairIndex v) (pairIndex_mem v)
    (fun h => huv (pairIndex_inj h))

theorem mesh_near (o : Site L) (h : 0 < M₀.step) (i : Net M₀.m) :
    Flux.Near M₀.width o (M₀.loc o i) := by
  apply near_points
  apply M₀.location o i
  apply in_square.mpr
  exact ⟨0,grid_mono h (zero_grid 0),congrFun shift_zero _⟩



theorem vertex_bound (o y : Site L) (hs : 0 < M₀.step) (hl : M₀.width ≤ L+3)
    (hk : M₀.step ≤ k) :
    ((univ.filter (fun u => M₀.loc o u ∈ points y k)).card)*M₀.step^2 ≤ 25*k^2 := by
  have he : M₀.step ≤ L+3 :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hl
  have hm := (mesh_scattered o hl).restrict
    (filter_subset (fun u => M₀.loc o u ∈ points y k) univ)
  apply (hm.near_size (o:=y) (t:=k) he (fun i hi => near_points (mem_filter.mp hi).2)).trans
  exact (Nat.pow_le_pow_left (show 2*(k+M₀.step)+1 ≤ 5*k by omega) 2).trans_eq
    (by ring)



theorem vertex_union (o : Site L) (hs : 0 < M₀.step) (hl : M₀.width ≤ L+3)
    (hk : M₀.step ≤ k) (I : Finset ι) (f : ι → Site L)
    (h : ∀ u : Net M₀.m, ¬P₀ (M₀.loc o u) → ∃ i ∈ I, M₀.loc o u ∈ points (f i) k) :
    ((univ.filter (fun u => ¬P₀ (M₀.loc o u))).card)*M₀.step^2 ≤ I.card*(25*k^2) := by
  let H := fun i => univ.filter (fun u => M₀.loc o u ∈ points (f i) k)
  have ht : univ.filter (fun u => ¬P₀ (M₀.loc o u)) ⊆ I.biUnion H := by
    intro u hu
    obtain ⟨i,hi,he⟩ := h u (mem_filter.mp hu).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  apply (Nat.mul_le_mul_right _ ((card_le_card ht).trans card_biUnion_le)).trans
  rw [sum_mul]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=I)
    (fun i _ => vertex_bound o (f i) hs hl hk)


end Hubbard.Compass
