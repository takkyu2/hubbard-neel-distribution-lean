module

public import Hubbard.CAR
public import Hubbard.Torus

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

/-- Two oriented bond directions, each used once together with its adjoint. -/
structure Lattice (X : Type) where
  next : X → Bool → X
  sign : X → ℝ
  unit : ∀ i, sign i * sign i = 1
  opposite : ∀ i a, sign (next i a) = -sign i

def squareBox {L : ℕ} (he : Even (L+3)) : Lattice (Site L) :=
  ⟨fun i a => i + project L (step a),Torus.sign,Torus.sign_sq,Torus.sign_step he⟩

/-- true is ↑ and false is ↓. Occupancy of each mode is a separate bit. -/
abbrev Mode (X : Type) := X × Bool
abbrev Ket (X : Type) := Wave (Mode X)
abbrev Operator (X : Type) := Op (Mode X)
abbrev Ordering (X : Type) := Fermion.Order (Mode X)

variable (G : Lattice X) (o : Ordering X)

def size (X : Type) [Fintype X] : ℂ := (Fintype.card X : ℂ)

def create (i : X) (s : Bool) : Operator X := c o (i,s) true
def destroy (i : X) (s : Bool) : Operator X := c o (i,s) false
def bilinear (i : X) (s : Bool) (j : X) (s' : Bool) : Operator X :=
  create o i s * destroy o j s'

def n (i : X) (s : Bool) : Operator X := bilinear o i s i s
def N (s : Bool) : Operator X := ∑ i, n o i s
def doublons : Operator X := ∑ i, n o i true * n o i false
def link (i j : X) (s : Bool) : Operator X :=
  bilinear o i s j s + bilinear o j s i s

def hopping : Operator X := ∑ i, ∑ a, ∑ s, link o i (G.next i a) s

/-- The physical electron Hamiltonian, with no chemical-potential or constant shift. -/
def H (t U : ℝ) : Operator X := (-(t:ℂ)) • hopping G o + (U:ℂ) • doublons o

def energy (t U : ℝ) (ψ : Ket X) : ℝ := (ev ψ (H G o t U)).re

def Half (ψ : Ket X) : Prop := (N o true + N o false) *ᵥ ψ = size X • ψ
def Balanced (ψ : Ket X) : Prop := ∀ s, N o s *ᵥ ψ = (size X / 2) • ψ

/-- Rayleigh minimization over the entire canonical half-filled subspace. -/
def Ground (t U : ℝ) (ψ : Ket X) : Prop :=
  mass ψ = 1 ∧ Half o ψ ∧ ∀ φ : Ket X, mass φ = 1 → Half o φ → energy G o t U ψ ≤ energy G o t U φ

def BalancedGround (t U : ℝ) (ψ : Ket X) : Prop :=
  mass ψ = 1 ∧ Balanced o ψ ∧ ∀ φ : Ket X, mass φ = 1 → Balanced o φ →
    energy G o t U ψ ≤ energy G o t U φ

def plus (i : X) : Operator X := bilinear o i true i false
def minus (i : X) : Operator X := bilinear o i false i true
def sz (i : X) : Operator X := (1/2:ℂ) • (n o i true - n o i false)
def sx (i : X) : Operator X := (1/2:ℂ) • (plus o i + minus o i)
def sy (i : X) : Operator X := (-Complex.I/2) • (plus o i - minus o i)

def TotalPlus : Operator X := ∑ i, plus o i
def TotalMinus : Operator X := ∑ i, minus o i

def Singlet (ψ : Ket X) : Prop := TotalPlus o *ᵥ ψ = 0 ∧ TotalMinus o *ᵥ ψ = 0

def Delta (i : X) : Operator X := destroy o i false * destroy o i true
def CDW (i : X) : Operator X := n o i true + n o i false - 1

def average (A : X → Operator X) : Operator X := (size X)⁻¹ • ∑ i, A i
def staggered (A : X → Operator X) : Operator X :=
  average (fun i => (G.sign i : ℂ) • A i)

def Mx := staggered G (sx o)
def My := staggered G (sy o)
def Mz := staggered G (sz o)
def Mp := staggered G (plus o)
def Mm := staggered G (minus o)

def along (a : ℝ × ℝ × ℝ) : Operator X :=
  (a.1:ℂ) • Mx G o + (a.2.1:ℂ) • My G o + (a.2.2:ℂ) • Mz G o

def sqSpin : Operator X := Mx G o ^ 2 + My G o ^ 2 + Mz G o ^ 2
def q (ψ : Ket X) : ℝ := (ev ψ (sqSpin G o)).re
def field := average (Delta o)
def p (ψ : Ket X) : ℝ := (ev ψ ((field o)ᴴ * field o)).re

/-- Charge is n↑+n↓−1. The pseudospin component is half of this variable. -/
def charge := staggered G (CDW o)
def pseudoX : Operator X := (1/2:ℂ) • ((field o)ᴴ + field o)
def pseudoY : Operator X := (-Complex.I/2) • ((field o)ᴴ - field o)
def pseudoZ : Operator X := (1/2:ℂ) • charge G o

def moment (ψ : Ket X) (A : Operator X) (k : ℕ) : ℝ := (ev ψ (A^k)).re

end Hubbard.Electron
