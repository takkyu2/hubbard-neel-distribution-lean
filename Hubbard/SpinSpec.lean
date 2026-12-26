module

public import Hubbard.StructureFactor

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

/-- Physical spin-1/2 order parameter, with the transverse Pauli normalization divided out. -/
def R : ℝ := Square.M (1/2) 1 2 / 2

/-- Two-point function of S¹. The order of the two sites is retained at coincident sites. -/
def xx (ω : State) (x y : Cell) : ℝ :=
  (ω [(x,true),(y,true)] + ω [(x,true),(y,false)] +
   ω [(x,false),(y,true)] + ω [(x,false),(y,false)]).re / 4

def heisEnergy (ω : State) : ℝ :=
  ∑ a : Bool, ((corr ω 0 (step a)).re + zz ω 0 (step a))

def HeisMin (ω : State) : Prop :=
  TI ω ∧ ∀ η, TI η → heisEnergy ω ≤ heisEnergy η

def eStar : ℝ := -Square.pressure (1/2) 1 2 + 1/2

/-- The two Euler subgroups, acting on all ordered local words. -/
structure Isotropic (ω : State) : Prop where
  azimuth : ∀ z : ℂ, ‖z‖ = 1 → phase z ω = ω
  meridian : ∀ a b : ℝ, a^2+b^2 = 1 → XY.spin a b ω = ω

def spatial (f : Cell → Cell) (ω : State) : State := fun w => ω (relabel f w)

def flipX (x : Cell) : Cell := (-x.1,x.2)

def timeReverse (ω : State) : State := fun w => conj (XY.spin 0 1 ω w)

/-- Fully symmetrized minimizers. The flip and swap generate the square point group.
Time reversal includes complex conjugation. -/
structure SymMin (ω : State) : Prop where
  ti : TI ω
  energy : heisEnergy ω = eStar
  iso : Isotropic ω
  mirror : spatial flipX ω = ω
  swap : spatial Prod.swap ω = ω
  reversal : timeReverse ω = ω

def weights : Set ℝ :=
  {r | ∃ (ω : State) (μ : Measure Brillouin), SymMin ω ∧
    Spectrum (xx ω 0) μ ∧ r = μ.real {Q}}

def gammaLower : ℝ := sInf weights

def gammaUpper : ℝ := sSup weights

end Hubbard
