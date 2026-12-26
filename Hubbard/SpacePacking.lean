module

public import Hubbard.PeriodicDistance
public import Hubbard.Packable
public import Hubbard.SlopeDegree

@[expose] public section
noncomputable section
open Classical Finset
open XY hiding single energy term grid
namespace Hubbard.Flux
open Electron Electron.Readout Signal
open LocalTurn.Tile hiding grid
variable {L n m b j k l d : ℕ} {z o x y : Site L} {S B R : Finset (Site L)}
    {τ υ : Site L → Site L} {i : Signal.Index}
variable {I Y : Type} {J : Finset I} {D : I → Finset (Site L)} {q : Site L → Y}
variable {s : ℕ} {v : Signal.Index}
variable {t : ℕ}
variable {ι : Type} {F H : Finset ι} {a : ι → Site L} {c : ℕ}
open Counts


def Scattered (F : Finset ι) (a : ι → Site L) (s : ℕ) :=
  (F : Set ι).PairwiseDisjoint fun i => points (a i) s

def Spaced (F : Finset ι) (a : ι → Site L) (s : ℕ) :=
  (F : Set ι).PairwiseDisjoint fun i => hood (a i) s

theorem Scattered.restrict (h : Scattered F a s) (hH : H ⊆ F) : Scattered H a s :=
  fun _ hi _ hj he => h (hH hi) (hH hj) he

theorem Spaced.restrict (h : Spaced F a s) (hH : H ⊆ F) : Spaced H a s :=
  fun _ hi _ hj he => h (hH hi) (hH hj) he

theorem Spaced.inside (h : Spaced F a s) {U : ι → Finset (Site L)}
    (hu : ∀ i ∈ F, U i ⊆ hood (a i) s) : (F : Set ι).PairwiseDisjoint U :=
  Set.PairwiseDisjoint.mono_on h fun _ hi => hu _ hi

theorem Spaced.core (h : Spaced F a s) (ht : t ≤ s) : Scattered F a t :=
  h.inside fun i _ => points_nest (Near.refl (a i) 0) (by omega)

theorem Scattered.area (h : Scattered F a s) (hs : s ≤ L+3) :
    (F.biUnion fun i => points (a i) s).card = F.card*s^2 := by
  rw [card_biUnion h]
  simp only [nodes_card _ hs,sum_const,smul_eq_mul]

theorem Scattered.near_size (h : Scattered F a s) (hs : s ≤ L+3)
    (ht : ∀ i ∈ F, Near t o (a i)) :
    F.card*s^2 ≤ (2*(t+s)+1)^2 := by
  rw [← h.area hs]
  apply le_trans _ (hood_card o (t+s))
  exact card_le_card (biUnion_subset.mpr fun i hi => points_nest (ht i hi) le_rfl)

def priceFactor (c : ℕ) := (2*(c+1)+1)^2

theorem Scattered.bounded (h : Scattered F a s) (hs : 0 < s) (hl : s ≤ L+3)
    (ht : ∀ i ∈ F, Near (c*s) o (a i)) : F.card ≤ priceFactor c := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < s^2)
  apply (h.near_size hl ht).trans
  rw [priceFactor,← mul_pow]
  apply Nat.pow_le_pow_left
  rw [add_mul,mul_assoc,add_mul,one_mul]
  omega



theorem Scattered.pack (h : Scattered F a s) (hs : 0 < s) (hl : s ≤ L+3)
    (c : ℕ) : Packable F (fun H => Spaced H a (c*s)) (priceFactor (2*c)) := by
  let B (i : ι) := F.filter fun j => Near (2*c*s) (a i) (a j)
  let R (j i : ι) := Disjoint (hood (a j) (c*s)) (hood (a i) (c*s))
  let _ : Std.Symm R := ⟨fun _ _ he => he.symm⟩
  apply packable (R:=R) (B:=B) _ (by unfold priceFactor;positivity)
  · intro i _ j hj hji
    have hn : ¬Near (2*c*s) (a i) (a j) := fun e => hji (mem_filter.mpr ⟨hj,e⟩)
    refine ⟨fun he => hn (by rw [he];exact Near.refl ..),disjoint_left.mpr ?_⟩
    intro x hx hy
    apply hn
    rw [mul_assoc,two_mul]
    exact (in_hood.mp hy).add (in_hood.mp hx).symm
  intro i _
  exact (h.restrict (show B i ⊆ F from filter_subset ..)).bounded (o:=a i)
    hs hl fun _ hj => (mem_filter.mp hj).2



theorem Scattered.degree (h : Scattered F a s) (hs : 0 < s) (hl : s ≤ L+3)
    {U : ι → Finset (Site L)} (hu : ∀ i ∈ F, U i ⊆ hood (a i) (c*s)) :
    Cascade.Degree F U (priceFactor c) := by
  intro x
  let _ : DecidableEq (Site L) := fun _ _ => Classical.propDecidable _
  apply Nat.cast_le.mpr
  exact (h.restrict (show F.filter (fun i => x ∈ U i) ⊆ F from filter_subset ..)).bounded
    (o:=x) hs hl fun i hi => (in_hood.mp (hu i (mem_filter.mp hi).1 (mem_filter.mp hi).2)).symm

theorem Spaced.degree (h : Spaced F a s) {U : ι → Finset (Site L)}
    (hu : ∀ i ∈ F, U i ⊆ hood (a i) s) : Cascade.Degree F U 1 := by
  intro x
  let _ : DecidableEq (Site L) := fun _ _ => Classical.propDecidable _
  rw [← Nat.cast_one (R:=ℝ)]
  apply Nat.cast_le.mpr
  apply card_le_one.mpr
  intro i hi j hj
  apply pairwiseDisjoint_iff.mp (h.inside hu) (mem_filter.mp hi).1 (mem_filter.mp hj).1
  exact ⟨x,mem_inter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩⟩


end Hubbard.Flux
