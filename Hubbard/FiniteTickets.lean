module

public import Hubbard.MaskBudget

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


def catalog (A : Stage) (o : Site L) :=
  (Classical.choose (offer o A.n A.D_pos)).image normalize

theorem catalog_menu (A : Stage) (o : Site L) : Menu o A.n A.D (catalog A o) :=
  (Classical.choose_spec (offer o A.n A.D_pos)).restrict.1

theorem catalog_end {t : Flux.Probe (arena o A.D) A.n A.D}
    (h : t ∈ catalog A o) : Endpoints t :=
  (Classical.choose_spec (offer o A.n A.D_pos)).restrict.2 _ h

structure Ticket (A : Stage) (B₁ : Allowance) (o : Site L) (q : Plane) where
  money : Budget A B₁ L
  M : Finset Label
  scope : M ⊆ A.highBook
  size : Frugal A M
  axis : Plane
  mem : axis ∈ A.F
  close : ‖axis.a-q.a‖ ≤ A.h/4
  test : Flux.Probe (arena o A.D) A.n A.D
  offered : test ∈ catalog A o

variable {T₁ : Ticket A B₁ o q}

def Ticket.mask (t : Ticket A B₁ o q) : Mask A B₁ o t.M :=
  maskOf t.money.bank o (t.size.cheap t.money.bank.geom.large.one t.scope)

def Ticket.code (t : Ticket A B₁ o q) :
    ↥(A.highBook.powerset) × ↥A.F × ↥(catalog A o) :=
  (⟨t.M,mem_powerset.mpr t.scope⟩,⟨t.axis,t.mem⟩,⟨t.test,t.offered⟩)

theorem Ticket.code_injective : Function.Injective (Ticket.code (A:=A) (B₁:=B₁) (o:=o) (q:=q)) := by
  rintro ⟨_,m,_,_,u,_,_,v,_⟩ ⟨_,m',_,_,u',_,_,v',_⟩ he
  obtain ⟨hm,hu,hv⟩ := (show m = m' ∧ u = u' ∧ v = v' from by simpa [code] using he)
  subst m' u' v'
  rfl

instance : Fintype (Ticket A B₁ o q) := Fintype.ofInjective Ticket.code Ticket.code_injective

def ticketLimit (A : Stage) :=
  2^A.highBook.card * (A.F.card * (6*(16*A.D+1)^2*(A.D+1)))+1

theorem ticket_count (A : Stage) (B₁ : Allowance) (o : Site L) (q : Plane) :
    Fintype.card (Option (Ticket A B₁ o q)) ≤ ticketLimit A := by
  rw [Fintype.card_option,ticketLimit]
  apply Nat.add_le_add_right
  apply (Fintype.card_le_of_injective Ticket.code Ticket.code_injective).trans
  simp only [Fintype.card_prod,Fintype.card_coe,card_powerset]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (catalog_menu A o).size)

def offTest (A : Stage) (o : Site L) : Flux.Probe (∅ : Finset (Site L)) A.n A.D :=
  ⟨0,by simp,A.n,A.n,Weave.reflexive _,Weave.reflexive _,frozen o A.D,
   False,False.elim,fixed_current _ A.D_pos⟩

abbrev Pick (A : Stage) (B₁ : Allowance) (o : Site L) (q : Plane) := Option (Ticket A B₁ o q)

def lot (r : Pick A B₁ o q) := r.elim ∅ fun _ => arena o A.D
def kept (r : Pick A B₁ o q) := r.elim ∅ fun t => t.mask.Z

def reading (r : Pick A B₁ o q) : Flux.Probe (lot r) A.n A.D :=
  match r with
  | none => offTest A o
  | some t => t.test

theorem kept_lot (r : Pick A B₁ o q) : kept r ⊆ lot r := by
  cases r with
  | none => exact Subset.refl _
  | some t => exact t.mask.in_arena

theorem lot_in (r : Pick A B₁ o q) : lot r ⊆ arena o A.D := by
  cases r with
  | none => exact empty_subset _
  | some t => exact Subset.refl _

theorem reading_none (A : Stage) (B₁ : Allowance) (o : Site L) (q : Plane)
    (G : ℕ → Site L → ℝ) : (reading (none : Pick A B₁ o q)).value G = 0 := by
  change (offTest A o).value G = 0
  simp [Flux.Probe.value,pairing]

end Hubbard.Compass
