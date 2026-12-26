module

public import Hubbard.DeckSafety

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


def readyParents (A : Stage) (O : ι → Site L) (R : Space (Site L)) :=
  univ.filter fun i => Favorable A O i R

def responders (A : Stage) (B₁ : Allowance) (O : ι → Site L) (R : Space (Site L))
    (q : Plane) := univ.filter fun i => responds A B₁ (O i) q R

def threshold (A : Stage) (k : ℝ) := k * (A.target.osc/(256*(palette A).card))

theorem Calibrated.palette (g : Calibrated A L) : (Compass.palette A).Nonempty :=
  g.ample.live.mono subset_union_left

theorem common_plane (g : Budget A B₁ L) (hr : RangeFit A L) (hf : Funded A L B₁)
    (h : ∀ i, ¬A.output R (O i)) :
    ∃ q ∈ palette A, (readyParents A O R).card ≤ (palette A).card * (responders A B₁ O R q).card := by
  obtain ⟨q,hq,hm⟩ := exists_max_image (palette A) (fun p => (responders A B₁ O R p).card)
    hr.cal.palette
  have hu : readyParents A O R ⊆ (palette A).biUnion (responders A B₁ O R) := by
    intro i hi
    have ht : Favorable A O i R := (mem_filter.mp hi).2
    obtain ⟨p,hp,he⟩ := ht.witness g hr hf (h i)
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  exact ⟨q,hq,(card_le_card hu).trans (card_biUnion_le.trans (by
    simpa using (sum_le_sum hm)))⟩

theorem responses (A : Stage) (B₁ : Allowance) (O : ι → Site L)
    (q : Plane) (R : Space (Site L)) :
    ∃ d : Deck A B₁ O q, (∀ i, quiet (d i) R) ∧
    ((responders A B₁ O R q).card:ℝ) * ((A.D:ℝ)*(A.target.osc/128)) ≤
      ∑ i, signalAt (d i) R := by
  let P := responders A B₁ O R q
  have hs : ∀ i, ∃ r : Pick A B₁ (O i) q, quiet r R ∧
      (if i ∈ P then (A.D:ℝ)*(A.target.osc/128) else 0) ≤ signalAt r R := by
    intro i
    by_cases hi : i ∈ P
    · obtain ⟨r,h₁,h₂⟩ := (mem_filter.mp hi).2
      exact ⟨r,h₁,by rw [ite_eq_left hi];exact h₂.le⟩
    exact ⟨none,empty_quiet _,by rw [ite_eq_right hi,empty_signal]⟩
  choose d hd ht using hs
  refine ⟨d,hd,le_trans ?_ (sum_le_sum (fun i (_ : i ∈ univ) => ht i))⟩
  simp [P]

theorem plane_gain {k s t D : ℝ} (ht : 0 < t) (hD : 0 < D)
    (ho : 0 ≤ d) (h : k ≤ 2*(t*s)) (h₁ : s*(D*(d/128)) ≤ z) :
    k*(d/(256*t)) ≤ z/D := by
  apply (le_div_iff₀ hD).mpr
  apply le_trans _ h₁
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ d/(256*t))) hD.le).trans ?_
  exact le_of_eq (by field_simp;ring)

variable [DecidableEq ι]

def aggregateEvent (d₁ : Deck A B₁ O q) : Set (Space (Site L)) :=
  {R | Cascade.coarse (intermediate A ι) (charge d₁) R = 0 ∧
    threshold A (Fintype.card ι) ≤ aggregate (readout d₁) q A.C A.x R}

theorem common_test (g : Budget A B₁ L) (hr : RangeFit A L) (hf : Funded A L B₁)
    (h : ∀ i, ¬A.output R (O i))
    (hh : Fintype.card ι ≤ 2*(readyParents A O R).card) :
    ∃ q ∈ palette A, ∃ d₁ : Deck A B₁ O q, R ∈ aggregateEvent d₁ := by
  obtain ⟨q,hq,hp⟩ := common_plane g hr hf h
  obtain ⟨d₁,he,hs⟩ := responses A B₁ O q R
  refine ⟨q,hq,d₁,deck_coarse he,?_⟩
  rw [deck_test,threshold]
  exact plane_gain (by exact_mod_cast hr.cal.palette.card_pos)
    (by exact_mod_cast A.D_pos) hf.osc (by exact_mod_cast hh.trans (Nat.mul_le_mul_left _ hp)) hs

theorem deck_count (A : Stage) (B₁ : Allowance) (O : ι → Site L) (q : Plane) :
    Fintype.card (Deck A B₁ O q) ≤ ticketLimit A ^ Fintype.card ι := by
  change Fintype.card (∀ i, Option (Ticket A B₁ (O i) q)) ≤ _
  rw [Fintype.card_pi]
  simpa using (Finset.prod_le_prod (s:=univ) (fun i (_ : i ∈ univ) => ticket_count A B₁ (O i) q))

end Hubbard.Compass
