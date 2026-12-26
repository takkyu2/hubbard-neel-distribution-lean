module

public import Hubbard.SignedWitness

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

variable {O : Finset (Flux.Probe (arena o s) n s)}



/-- Only the two endpoint meshes will be calibrated against dyadic
child windows. A probe representing a test on all inputs can always
be normalized to these two endpoints. -/
def snap (n j : ℕ) := if j = n then n else 2*n

theorem snap_between (n j : ℕ) : Between n (snap n j) := by
  unfold Between snap
  split <;> omega

theorem snap_lo (n : ℕ) : snap n n = n := ite_eq_left rfl

theorem snap_hi (n : ℕ) : snap n (2*n) = 2*n := by
  unfold snap
  split <;> omega

def normalize (P : Flux.Probe Q n s) : Flux.Probe Q n s :=
  ⟨P.offset,P.short,snap n P.left,snap n P.right,snap_between _ _,snap_between _ _,
    P.weight,P.linked,fun h => congrArg (snap n) (P.eq h),P.flow⟩

def Endpoints (P : Flux.Probe Q n s) :=
  (P.left = n ∨ P.left = 2*n) ∧ (P.right = n ∨ P.right = 2*n)

theorem normalize_value (P : Flux.Probe Q n s) (G : ℕ → Site L → ℝ) :
    (normalize P).value G = P.value (fun j => G (snap n j)) := rfl

theorem Menu.restrict (H : Menu o n s O) :
    Menu o n s (O.image normalize) ∧ ∀ P ∈ O.image normalize, Endpoints P := by
  refine ⟨⟨card_image_le.trans H.size,?_,?_,?_⟩,?_⟩
  · intro P hP
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hP
    exact mem_image.mpr ⟨V.reverse,H.flip _ hV,rfl⟩
  · intro z hz b k hk
    obtain ⟨P,hP,he⟩ := H.move z hz b k hk
    refine ⟨normalize P,mem_image_of_mem _ hP,fun G => ?_⟩
    rw [normalize_value,he]
    simp only [axisCost,snap_hi]
  · intro z hz
    obtain ⟨P,hP,he⟩ := H.level z hz
    refine ⟨normalize P,mem_image_of_mem _ hP,fun G => ?_⟩
    rw [normalize_value,he]
    simp only [meshCost,snap_hi,snap_lo]
  intro P hP
  obtain ⟨V,hV,rfl⟩ := mem_image.mp hP
  simp only [Endpoints,normalize,snap]
  split_ifs <;> simp



theorem east_inside (hz : y₀ ∈ points o s) (hy : Flux.shift (1,1) y₀ ∈ points o s) :
    east y₀ ∈ points o s := by
  obtain ⟨u,hu,rfl⟩ := in_square.mp hz
  obtain ⟨v,hv,he⟩ := in_square.mp hy
  apply in_square.mpr
  refine ⟨(v.1,u.2),in_grid.mpr ⟨(in_grid.mp hv).1,(in_grid.mp hu).2⟩,?_⟩
  apply Prod.ext
  · have hh := congrArg Prod.fst he
    exact hh
  simp [east,Flux.shift,walk,LocalTurn.Tile.node]

theorem diagonal_wall (o : Site L) (s : ℕ) (B : Finset (Site L)) :
    (wall (points o s) B (Flux.shift (1,1))).card ≤ perimeter (points o s) B east north := by
  let A := wall (points o s) B (Flux.shift (1,1))
  let F := wall (points o s) B east
  let G := wall (points o s) B north
  have ht : (A \ F).card ≤ G.card := by
    apply card_le_card_of_injOn east
    · intro z hz
      obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hx,hy,hd⟩ := mem_filter.mp h₁
      have hb := east_inside hx hy
      have hh : z ∈ B ↔ east z ∈ B := by
        by_contra hn
        exact h₂ (mem_filter.mpr ⟨hx,hb,hn⟩)
      have he : north (east z) = Flux.shift (1,1) z := by
        unfold north east Flux.shift
        rw [walk_walk];rfl
      exact mem_filter.mpr ⟨hb,he.symm ▸ hy,by rw [he];exact fun hn => hd (hh.trans hn)⟩
    exact (shift_inj (1,0)).injOn
  exact (card_le_card (show A ⊆ F ∪ (A \ F) from fun i hi => by
    simp only [mem_union,Finset.mem_sdiff,hi,true_and];tauto)).trans
      ((card_union_le ..).trans (Nat.add_le_add (le_refl F.card) ht))



theorem short_wall (o : Site L) (s : ℕ) (B : Finset (Site L)) {t : Signal.Index}
    (h : t.1 ≤ 1 ∧ t.2 ≤ 1) :
    (wall (points o s) B (Flux.shift t)).card ≤ perimeter (points o s) B east north := by
  rcases t with ⟨i,j⟩
  dsimp at h
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · rw [show ((0,0):Signal.Index) = 0 from rfl,shift_zero]
    simp [wall]
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _
  exact diagonal_wall o s B


end Hubbard.Compass
