module

public import Hubbard.FiniteTickets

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


def penalty (r : Pick A B₁ o q) (t : Label) : Space (Site L) → ℝ :=
  r.elim (fun _ => 0) fun u =>
    if t ∈ u.M then fun _ => 0 else bell A o u.mask.root u.axis t

def quiet (r : Pick A B₁ o q) (R : Space (Site L)) :=
  ∀ t ∈ A.highBook, penalty r t R = 0

def signalAt (r : Pick A B₁ o q) (R : Space (Site L)) :=
  (reading r).value (chart q A.C R)

theorem empty_quiet (R : Space (Site L)) : quiet (none : Pick A B₁ o q) R := fun _ _ => rfl

theorem empty_signal (R : Space (Site L)) : signalAt (none : Pick A B₁ o q) R = 0 :=
  reading_none ..

theorem penalty_live {u : Ticket A B₁ o q} (h : sh ∉ u.M) :
    penalty (some u) sh = bell A o u.mask.root u.axis sh := by
  change (if sh ∈ u.M then _ else _) = _
  rw [ite_eq_right h]

theorem Ticket.quiet {u : Ticket A B₁ o q}
    (h : ∀ t ∈ A.highBook, t ∉ u.M → bell A o u.mask.root u.axis t R = 0) :
    Compass.quiet (some u) R := by
  intro t ht
  by_cases hn : t ∈ u.M
  · simp [penalty,hn]
  rw [penalty_live hn,h _ ht hn]

def responds (A : Stage) (B₁ : Allowance) (o : Site L) (q : Plane) (R : Space (Site L)) :=
  ∃ r : Pick A B₁ o q, quiet r R ∧ (A.D:ℝ)*(A.target.osc/128) < signalAt r R

theorem Favorable.witness (h : Favorable A O i₀ R)
    (g : Budget A B₁ L) (hr : RangeFit A L) (hf : Funded A L B₁)
    (hl : ¬A.output R (O i₀)) : ∃ q ∈ palette A, responds A B₁ (O i₀) q R := by
  let M := upper A (flawed A (O i₀) R)
  have hm : M ⊆ A.highBook := inter_subset_right
  have hs : Frugal A M := h.1.down inter_subset_left
  let N := maskOf g.bank (O i₀) (hs.cheap g.bank.geom.large.one hm)
  obtain ⟨p,hp,he⟩ := (full_list g.bank.geom (O i₀) R).prescribe hr.cal N
  have ha : Authorized N p R := fun t ht hn => by rw [he _ ht hn];norm_num
  obtain ⟨a,h₁⟩ := ha.light hr.cal hf hp
  obtain ⟨q,hq,h₂,P,hP,h₃⟩ := h₁.detect (g.dense hr h N) (catalog_menu ..) hl
  let u : Ticket A B₁ (O i₀) q := ⟨g,M,hm,hs,p,hp,h₂,P,hP⟩
  exact ⟨q,hq,some u,Ticket.quiet he,h₃⟩

theorem penalty_cases (r : Pick A B₁ o q) (s : Label) :
    penalty r s = (fun _ => 0) ∨
    ∃ z p, penalty r s = bell A o z p s := by
  cases r with
  | none => exact .inl rfl
  | some u =>
    by_cases h : s ∈ u.M
    · exact .inl (by simp [penalty,h])
    exact .inr ⟨_,_,penalty_live h⟩

theorem penalty_success (r : Pick A B₁ o q) (hs : sh.1 < A.splitAt)
    (hl : A.splitAt ≤ A.top) (hn : R ∉ lost A o sh) : penalty r sh R = 0 := by
  rcases penalty_cases r sh with h|⟨z,p,h⟩
  · rw [h]
  rw [h]
  exact bell_off hn fun he => (hs.not_ge (hl.trans he.ge)).elim

end Hubbard.Compass
