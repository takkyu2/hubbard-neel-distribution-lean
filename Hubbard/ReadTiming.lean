module

public import Hubbard.CircuitInduction
public import Hubbard.HeatTerminal
public import Hubbard.PulseHeat

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
open Mask
variable {o} {G : Lattice X} {d m n : ℕ}

variable {b b' c : ℝ}

open ChargeFlow Support
variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {Y Ω : Finset (Site L)} {V : Operator (Site L)} {p : Site L}
local notation "Λ" => squareBox he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Operator (Site L) →L[ℝ] E} {T r e R J : ℝ} {q : ℕ}

variable {δ : ℝ}

variable {a : Bond L} {x₀ y₀ : Site L}

open Set
variable {N : ℕ} {u P : ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] E}
local notation "H₀" => K he ω r e
local notation "Hs" => spinGenerator he ω

variable {v t : ℝ} {f g : ℝ → E}

variable {U : Operator (Site L)} {l j₀ : ℕ}
  {F : ℝ → Operator (Site L) →L[ℝ] Operator (Site L) →L[ℝ] E}

open scoped ComplexOrder
variable {s₀ t₀ : ℝ}
  {Ψ : Operator (Site L) →L[ℝ] E}

variable {ξ : ℝ} {D : Operator (Site L)}

variable {M : ℕ}

variable {Gm : ℝ → Operator (Site L)}

variable {α β : ℝ} {k : ℕ}
  {Live : ℕ → (Operator (Site L) →L[ℝ] E) → Prop}



/-- Parameters shared by every step of the reduction. -/
structure Timing where
  depth : ℕ
  degree : ℕ
  wait : ℝ
  price : ℝ
  drift : ℝ
  flash : ℝ
  scale : ℝ

namespace Timing

variable (p : Timing)

/-- Time to the left of an unresolved insertion. -/
def before (k : ℕ) := (k+1:ℝ) * p.wait

/-- Time to the right. -/
def after (k : ℕ) := p.wait + k * p.drift

def jump := p.scale^2
def error (r : ℝ) := loss p.wait r p.depth

theorem before_step (k : ℕ) : p.before (k+1) = p.wait + p.before k := by
  unfold before;push_cast;ring

theorem after_step (k : ℕ) : p.after (k+1) = p.after k + p.drift := by
  unfold after;push_cast;ring

def span := p.before (3*p.depth) + p.after (3*p.depth)

end Timing

variable {π₀ : Timing}



/-- Numerical requirements. There is no quantification over observations,
electron states or circuits in this predicate. -/
structure Feasible (he : Even (L+3)) (Y : Finset (Site L)) (p : Timing)
    (r β c : ℝ) : Prop where
  weight : 1 ≤ p.scale
  base : 0 ≤ β
  cap : 1 ≤ p.scale^p.depth * β
  positive : 0 < p.drift * r^2
  rate : Budget p.degree p.wait p.price r p.drift
  memory : Window p.wait r p.jump (p.error r) p.depth
  one : 1 ≤ p.degree
  tail : |r| * price 24 p.depth ≤ 1/8
  depth_cost : price 24 (p.degree+1) ≤ p.price
  decay : Real.exp (-p.wait) ≤ burst r p.jump p.depth
  short : 0 < p.flash
  width : 2*p.flash ≤ p.wait
  support : ∀ n < p.depth,
    32*(((Halo.grow Y (n+p.degree)).card+2*p.degree:ℕ):ℝ) ≤ p.price
  short_cost : ∀ n < p.depth,
    2*p.flash * kickCost (Halo.grow Y (n+p.degree+1)) r ≤ 1
  length : ∀ n < p.depth, Mask.duration (Halo.grow Y n) ≤ p.drift
  merge : ∀ n < p.depth, ∀ t ∈ Icc 0 (max (p.before (3*p.depth)) (Mask.duration (Halo.grow Y n))),
    Affordable he (Halo.grow Y (n+4*p.depth)) t r p.jump (p.error r) β p.depth
  diagonal : ∀ n < p.depth, ∀ R : ℝ, β ≤ R →
    diagonalCost he (Halo.grow Y n) p.depth r p.jump (p.error r) R c ≤ R
  step : ∀ n < p.depth, ∀ R : ℝ, β ≤ R → ∀ t ∈ Icc 0 (p.before (3*p.depth)),
    readCost he Y n p.degree p.depth p.drift t r p.jump (p.error r) R +
      Grid.fee p.degree * seatCost p.degree p.flash (R / p.scale) ≤ 2*(p.drift*r^2)*R


end Charge
end Hubbard.Electron
