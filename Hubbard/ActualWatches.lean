module

public import Hubbard.LocalIncidence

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

variable {d₁ : Deck A B₁ O q} {z₂ : Issue A ι}

open MeasureTheory
variable {μ ν : Measure (Space (Site L))}

open Counts
variable {κ : Type} {W₁ : Finset κ} {a₁ : κ → Site L} {ev : κ → Set (Space (Site L))}


structure ScanBudget (A : Stage) : Prop where
  tails : TailBudget A
  gap : Middle A.x A.gap
  huge : Huge (A.gap/4)
  top : logEdge A.middle ≤ 94/100*A.x
  pack : (packing:ℝ) ≤ exp A.gap
  bottom : 16*A.gap ≤ costAt A.bottom
  small : (9*(2:ℝ)^A.bridge)^2 ≤ exp (A.gap/4)
  short : (9*(2:ℝ)^A.middle)^2 ≤ powR A.x (17/100)
  count : ((A.rank:ℝ)+1) ≤ exp (A.gap/4)

theorem logEdge_mono (hj : j ≤ k) : logEdge j ≤ logEdge k := by
  rw [← exp_le_exp,exp_edge,exp_edge]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hj)

theorem costAt_mono (hj : j ≤ k) : costAt j ≤ costAt k :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left (logEdge_mono hj) (by norm_num : (0:ℝ) ≤ 8/10))

theorem Children.small (h : Children A O μ) (v : ScanBudget A) (g : RangeFit A L)
    (hs : Separate A O) (hj : j ∈ A.tiny) :
    Watch.Small (lens A O j) μ (cells (board A O)) A.x (Fintype.card ι) A.gap := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have hh := g.cal.geom
  have ht := hu.trans (hh.mid.trans hh.last)
  have hc := Nat.pow_le_pow_left (hh.reach_le le_rfl hu) 2
  have hw : (((9*2^A.bridge)^2:ℕ):ℝ) ≤ exp (A.gap/4) := by exact_mod_cast v.small
  refine ⟨h.lens_input v.tails g hs hl ht,v.pack,v.bottom.trans (costAt_mono hl),
    (logEdge_mono (hu.trans hh.third)).trans v.top,fun _ _ => filter_subset ..,?_,?_⟩
  · intro z _
    exact (Nat.cast_le.mpr ((hs.scopes_direct g ht z).trans hc)).trans hw
  intro t _
  have he := (scopes_reverse A O j (cells (board A O)) t).trans
    ((Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.le_add_right (reach A j) (2^j))) 1) 2).trans hc)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ((Nat.cast_le.mpr he).trans hw)
  intro z hz
  simp only [Finset.mem_filter] at hz ⊢
  exact hz

theorem Children.short (h : Children A O μ) (v : ScanBudget A) (g : RangeFit A L)
    (hs : Separate A O) (hj : j ∈ A.short) :
    Watch.Short (lens A O j) μ (cells (board A O)) A.x (Fintype.card ι) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have hh := g.cal.geom
  have ht := hu.le.trans (hh.fourth.trans (hh.fifth.trans hh.last))
  have hc := Nat.pow_le_pow_left (hh.reach_le hh.third hu.le) 2
  have hw : (((9*2^A.middle)^2:ℕ):ℝ) ≤ powR A.x (17/100) := by exact_mod_cast v.short
  refine ⟨h.lens_input v.tails g hs ((hh.order.trans hh.second).trans hl) ht,v.tails.packing,
    v.tails.rising _ hl,(logEdge_mono hu.le).trans v.top,fun _ _ => filter_subset ..,?_⟩
  intro t _
  have he := (scopes_reverse A O j (cells (board A O)) t).trans
    ((Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.le_add_right (reach A j) (2^j))) 1) 2).trans hc)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ((Nat.cast_le.mpr he).trans hw)
  intro z hz
  simp only [Finset.mem_filter] at hz ⊢
  exact hz

theorem board_cap (g : Geometry A L) (O : ι → Site L) :
    tally (board A O) ≤ Fintype.card ι * (64*(A.D:ℝ))^2 := by
  apply tally_cap
  intro i
  rw [board,arena,nodes_card _ g.size]
  exact_mod_cast le_rfl

theorem Children.watch [Nonempty ι] (h : Children A O μ) (v : ScanBudget A)
    (g : RangeFit A L) (hs : Separate A O) : Watching A O μ := by
  have hh := g.cal.geom
  have he (S : Finset ℕ) (ht : ∀ j ∈ S, j ≤ A.rank) : (S.card:ℝ) ≤ exp (A.gap/4) := by
    apply le_trans _ v.count
    have hu : S ⊆ range (A.rank+1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (ht _ hj))
    exact_mod_cast (card_le_card hu).trans_eq (card_range _)
  refine ⟨v.gap,v.huge,by exact_mod_cast Fintype.card_pos (α:=ι),
    fun _ hj => h.small v g hs hj,fun _ hj => h.short v g hs hj,
    he _ (fun j hj => (mem_Icc.mp hj).2.trans (hh.mid.trans (hh.last.trans hh.child.le))),
    he _ (fun j hj => (mem_Ico.mp hj).2.le.trans
      (hh.fourth.trans (hh.fifth.trans (hh.last.trans hh.child.le)))),?_⟩
  rw [Cascade.Bulk,cells_card]
  exact (board_cap hh O).trans (mul_le_mul_of_nonneg_left
    ((v.tails.volume.per).trans (powR_mono v.tails.volume.huge.nn (by norm_num)))
    (by positivity))

end Hubbard.Compass
