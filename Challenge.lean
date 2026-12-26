module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Néel order and pair condensation in the half-filled square-lattice Hubbard model -/
@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open scoped ComplexConjugate Matrix
namespace HalfFilled
/-- Lattice sites, with addition acting by translations. -/
abbrev Cell := ℤ × ℤ
/-- Occupation bits indexed by a finite set of modes. -/
abbrev Config (X : Type) := X → Bool
/-- Complex amplitudes in the occupation basis. -/
abbrev Wave (X : Type) := Config X → ℂ
/-- Matrices on the occupation basis. -/
abbrev Op (X : Type) := Matrix (Config X) (Config X) ℂ
/-- Ordered list of sites and ladder signs. True means raising. -/
abbrev Word (X : Type) := List (X × Bool)
/-- Joint expectations of finite ladder words, subject below to TI. -/
abbrev State := Word Cell → ℂ
/-- Cartesian coordinates of a real direction. -/
abbrev Axis := ℝ × ℝ × ℝ
/-- The direction has Euclidean length one. -/
def UnitAxis (a : Axis) := a.1^2 + a.2.1^2 + a.2.2^2 = 1
/-- Use the same enumeration of occupation configurations in generic
and site-specific matrix products. -/
local instance (priority := high) strings (Y : Type) [Fintype Y] : Fintype (Config Y) :=
  Pi.instFintype
/-- The two positive unit steps of the square lattice. -/
def step (b : Bool) : Cell := if b then (0,1) else (1,0)

variable {X : Type}
/-- On the occupation basis, true raises and false lowers the indicated bit. -/
def flip (i : X) (b : Bool) : Op X :=
  Matrix.of fun σ τ => if σ i = b ∧ τ = Function.update σ i (!b) then 1 else 0
/-- Squared Hilbert norm. -/
def mass [Fintype X] (v : Wave X) := ∑ σ, ‖v σ‖^2
/-- Matrix expectation in the given vector. -/
def mean [Fintype X] (v : Wave X) (A : Op X) : ℂ :=
  ∑ σ, conj (v σ) * (A *ᵥ v) σ

/-! ## Infinite spin system and radius -/
/-- Expectations of spin ladder operators in a fixed order for a finite vector. -/
def vectorState [Fintype X] (v : Wave X) (w : Word X) :=
  mean v (w.map fun z => flip z.1 z.2).prod
/-- Apply a map to the sites without changing order or signs. -/
def shift (f : X → Cell) (w : Word X) : Word Cell := w.map fun z => (f z.1,z.2)
/-- The same state restricted to each finite set is a density matrix state. -/
def TI (ω : State) : Prop :=
  (∀ (Y : Type) [Fintype Y] (e : Y ↪ Cell),
    (fun w => ω (shift e w)) ∈ closedConvexHull ℝ
      {m | ∃ v : Wave Y, mass v = 1 ∧ m = vectorState v}) ∧
  ∀ i : Cell, ∀ w, ω (shift (i + ·) w) = ω w
/-- Expectation of a raising operator followed by a lowering operator. -/
def corr (ω : State) (i j : Cell) := ω [(i,true),(j,false)]
/-- Real part of the joint up-spin occupation. -/
def joint (ω : State) (i j : Cell) := (ω [(i,true),(i,false),(j,true),(j,false)]).re
/-- The variational definition of M at t = 1/2, K = 1, chemical potential 2. -/
def energyXXZ (ω : State) : ℝ :=
  -2 * (1/2) * (∑ a : Bool, (corr ω 0 (step a)).re) - 2 * (corr ω 0 0).re +
    1 * (∑ a : Bool, joint ω 0 (step a))
/-- Largest x magnetization in Pauli units among XXZ minima. -/
def M := sSup {x : ℝ | ∃ ω : State,
  (TI ω ∧ ∀ η, TI η → energyXXZ ω ≤ energyXXZ η) ∧
    x = (ω [(0,false)] + ω [(0,true)]).re}
/-- Physical spin radius, with spin equal to half the Pauli matrix. -/
def R := M/2
/-- Heisenberg exchange per site along the two positive bonds. -/
def spinEnergy (ω : State) : ℝ :=
  ∑ a : Bool, ((corr ω 0 (step a)).re +
    (joint ω 0 (step a) - ((corr ω 0 0).re + (corr ω (step a) (step a)).re)/2 + 1/4))
/-- Energy minimum over all translation-invariant spin states. -/
def minimum (ω : State) := TI ω ∧ ∀ η, TI η → spinEnergy ω ≤ spinEnergy η
/-- Insert a fixed word on the left in all expectations. -/
def prepend (u : Word Cell) (ω : State) : State := fun v => ω (u++v)
/-- Rotation in the xz plane expressed on the S⁺, S⁻ word algebra. -/
def turn (a b : ℝ) (ω : State) : Word Cell → ℂ
  | [] => ω []
  | (i,c)::w =>
    (a:ℂ)^2 * turn a b (prepend [(i,c)] ω) w -
    (b:ℂ)^2 * turn a b (prepend [(i,!c)] ω) w +
    ((a:ℂ)*b) * (turn a b ω w - 2 * turn a b (prepend [(i,true),(i,false)] ω) w)
/-- Invariance under z rotations and rotations in the xz plane. -/
def isotropic (ω : State) : Prop :=
  (∀ z : ℂ, ‖z‖ = 1 →
    (fun w : Word Cell => (w.map fun c => if c.2 then conj z else z).prod * ω w) = ω) ∧
  ∀ a b : ℝ, a^2+b^2 = 1 → turn a b ω = ω
/-- Brillouin torus in multiplicative coordinates. -/
abbrev Zone := Circle × Circle
/-- Finite measure with the physical x-spin two-point Fourier coefficients. -/
def spectrum (ω : State) (μ : Measure Zone) : Prop :=
  IsFiniteMeasure μ ∧ ∀ i : Cell,
    (∫ k, ((k.1 ^ i.1 * k.2 ^ i.2 : Circle) : ℂ) ∂μ) =
      (((ω [(0,true),(i,true)] + ω [(0,true),(i,false)] +
        ω [(0,false),(i,true)] + ω [(0,false),(i,false)]).re / 4 : ℝ) : ℂ)
/-- Possible masses at momentum (π,π) for isotropic minima. -/
def weights := {x | ∃ ω μ, minimum ω ∧ isotropic ω ∧ spectrum ω μ ∧
  x = μ.real {((-1,-1) : Zone)}}
/-- Unique isotropic translation-invariant minimum and common Bragg weight. -/
def SpinClaim : Prop :=
  (∃! ω, minimum ω ∧ isotropic ω) ∧
  (∀ ω, minimum ω → isotropic ω → ∃ μ, spectrum ω μ) ∧
  weights = {R^2/3} ∧ sInf weights = R^2/3 ∧ sSup weights = R^2/3

/-! ## Electronic Hilbert space and Hamiltonian -/
/-- The physical side is m+1, so positive even sides include 2. -/
abbrev Site (m : ℕ) := ZMod (m+1) × ZMod (m+1)
/-- A site and a spin bit. -/
abbrev Mode (m : ℕ) := Site m × Bool
/-- Any injective numbering of the modes for the fermion signs. -/
abbrev Order (m : ℕ) := Mode m ↪ ℕ
/-- Electronic vectors on all modes of the torus. -/
abbrev Ket (m : ℕ) := Wave (Mode m)
/-- Matrices on the full electronic Fock space. -/
abbrev Operator (m : ℕ) := Op (Mode m)

variable {m : ℕ}
/-- Positive nearest neighbour with periodic boundary. -/
def neighbour (i : Site m) (a : Bool) : Site m :=
  i + (((step a).1,(step a).2) : Site m)
/-- Alternating sublattice sign. -/
def checker (i : Site m) : ℝ := (-1:ℝ)^((i.1.val:ℤ) + i.2.val)
/-- Number of sites, embedded into the complex numbers. -/
def V (m : ℕ) : ℂ := (Fintype.card (Site m) : ℂ)
/-- true is spin up. The last Boolean selects creation or annihilation.
An occupied preceding mode contributes one sign. -/
def fermion (o : Order m) (i : Site m) (s b : Bool) : Operator m :=
  Matrix.diagonal (fun σ : Config (Mode m) =>
    ∏ j, if σ j then (if o j < o (i,s) then (-1:ℂ) else 1) else 1) * flip (i,s) b

variable (o : Order m)
/-- Create one electron after annihilating one in the indicated modes. -/
def E (i : Site m) (s : Bool) (j : Site m) (a : Bool) :=
  fermion o i s true * fermion o j a false
/-- Local occupation of one spin species. -/
def n (i : Site m) (s : Bool) := E o i s i s
/-- Number operator for one spin species. -/
def N (s : Bool) := ∑ i, n o i s
/-- Canonical half filling. The total electron number equals the number of sites. -/
def half (v : Ket m) := (N o true + N o false) *ᵥ v = V m • v
/-- Each positive-direction link and its reverse. At side two there
are two periodic bonds per unordered nearest-neighbour pair. -/
def H (t u : ℝ) : Operator m :=
  (-(t:ℂ)) • (∑ i, ∑ a, ∑ s, (E o i s (neighbour i a) s + E o (neighbour i a) s i s)) +
    (u:ℂ) • (∑ i, n o i true * n o i false)
/-- Unit vector minimizing the energy over the full half-filled sector. -/
def ground (t u : ℝ) (v : Ket m) : Prop :=
  mass v = 1 ∧ half o v ∧ ∀ w : Ket m, mass w = 1 → half o w →
    (mean v (H o t u)).re ≤ (mean w (H o t u)).re
/-- Local physical spin in the x direction. -/
def sx (i : Site m) := (1/2:ℂ) • (E o i true i false + E o i false i true)
/-- Local physical spin in the y direction. -/
def sy (i : Site m) := (-Complex.I/2) • (E o i true i false - E o i false i true)
/-- Local physical spin in the z direction. -/
def sz (i : Site m) := (1/2:ℂ) • (n o i true - n o i false)
/-- Alternating sum divided by the volume. -/
def stagger (S : Site m → Operator m) := (V m)⁻¹ • ∑ i, (checker i:ℂ) • S i
/-- Component of the staggered spin average along a. -/
def magnetization (a : Axis) :=
  (a.1:ℂ) • stagger (sx o) + (a.2.1:ℂ) • stagger (sy o) + (a.2.2:ℂ) • stagger (sz o)
/-- Onsite pair annihilation, with the up electron removed first. -/
def Delta (i : Site m) := fermion o i false false * fermion o i true false
/-- Uniform mean of the pair annihilation operators. -/
def D := (V m)⁻¹ • ∑ i, Delta o i
/-- Alternating mean of the density relative to one. -/
def charge := stagger (fun i => n o i true + n o i false - 1)
/-- Projection of the two pair quadratures and half the staggered charge. -/
def pseudospin (a : Axis) :=
  (a.1:ℂ) • ((1/2:ℂ) • ((D o)ᴴ + D o)) +
  (a.2.1:ℂ) • ((-Complex.I/2) • ((D o)ᴴ - D o)) +
  (a.2.2:ℂ) • ((1/2:ℂ) • charge o)
/-- One torus and independent canonical ground vectors at couplings u and −u. -/
structure Box where
  index : ℕ
  even : Even (index+1)
  order : Order index
  t : ℝ
  u : ℝ
  ht : 0 < t
  hu : 0 < u
  v : Ket index
  w : Ket index
  rep : ground order t u v
  att : ground order t (-u) w

namespace Box

variable (i : Box)
/-- Physical period. -/
def side := i.index+1
/-- Positive hopping divided by the interaction magnitude. -/
def ratio := i.t/i.u
/-- Sum of the three second moments of staggered magnetization. -/
def q :=
  (mean i.v (stagger (sx i.order) ^ 2 + stagger (sy i.order) ^ 2 +
    stagger (sz i.order) ^ 2)).re
/-- The untruncated double sum, including equal sites, with its complex value. -/
def p : ℂ :=
  (V i.index ^ 2)⁻¹ * ∑ x, ∑ y, mean i.w ((Delta i.order x)ᴴ * Delta i.order y)
/-- Repulsive magnetization moment, with no symmetrization. -/
def moment (a : Axis) (k : ℕ) := (mean i.v (magnetization i.order a ^ k)).re
/-- Attractive pseudospin moment. -/
def pairMoment (a : Axis) (k : ℕ) := (mean i.w (pseudospin i.order a ^ k)).re
/-- Attractive charge moment, with no factor of one half. -/
def chargeMoment (k : ℕ) := (mean i.w (charge i.order ^ k)).re
/-- Ordered product of repulsive magnetization components in expectation. -/
def spinWord (as : List Axis) := mean i.v (as.map (magnetization i.order)).prod
/-- Ordered product of attractive pseudospin components in expectation. -/
def pairWord (as : List Axis) := mean i.w (as.map (pseudospin i.order)).prod

end Box
/-- Diverging periods and vanishing positive ratios, at arbitrary relative rates. -/
def Joint (s : ℕ → Box) := Tendsto (fun j => (s j).side) atTop atTop ∧
  Tendsto (fun j => (s j).ratio) atTop (𝓝 0)
/-- One observable at a time. The rows of U give an orthonormal eigenbasis. -/
def spectral (v : Ket m) (A : Operator m) (μ : ProbabilityMeasure ℝ) :=
  ∃ (U : Operator m) (r : Config (Mode m) → ℝ),
    Uᴴ * U = 1 ∧ A = Uᴴ * Matrix.diagonal (fun σ => (r σ:ℂ)) * U ∧
    (μ : Measure ℝ) = ∑ σ, ENNReal.ofReal (‖(U *ᵥ v) σ‖^2) • Measure.dirac (r σ)
/-- Spectral law of one magnetization component. -/
def Box.spinLaw (i : Box) (a : Axis) := spectral i.v (magnetization i.order a)
/-- Spectral law of one pseudospin component. -/
def Box.pairLaw (i : Box) (a : Axis) := spectral i.w (pseudospin i.order a)
/-- Spectral law of the staggered charge. -/
def Box.chargeLaw (i : Box) := spectral i.w (charge i.order)

/-! ## Conclusions -/
/-- Weak convergence against every bounded continuous real-valued test. -/
def IntervalLaw (r : ℝ) (μ : ℕ → ProbabilityMeasure ℝ) :=
  ∀ f : BoundedContinuousFunction ℝ ℝ, Tendsto (fun j => ∫ x, f x ∂(μ j : Measure ℝ)) atTop
    (𝓝 ((∫ x in Set.Ioc (-r) r, f x ∂volume) / (2*r)))
/-- Three-dimensional Euclidean space with its volume measure. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)
/-- Interpret the three entries as Euclidean coordinates. -/
def vector (a : Axis) : Space := WithLp.toLp 2 ![a.1,a.2.1,a.2.2]
/-- Surface area on the unit sphere, before normalization. -/
def area := (volume : Measure Space).toSphere
/-- The surface integral of an ordered word in the classical limit. -/
def surfaceMoment (as : List Axis) : ℂ :=
  (((∫ d, (as.map (fun a => R * inner ℝ (vector a) d.val)).prod ∂area) /
    area.real Set.univ : ℝ) : ℂ)
/-- Nonvacuity, finite-volume identities and existence of the spectral laws. -/
def FiniteClaim : Prop :=
  (∀ (j : ℕ), Even (j+1) → ∀ (order : Order j) (t u : ℝ),
    ∃ v, ground order t u v) ∧
  (∀ i : Box, i.p = ↑((2/3:ℝ) * i.q) ∧
    (∀ as, i.pairWord as = i.spinWord as) ∧
    (∀ a, UnitAxis a → ∃ μ, i.spinLaw a μ ∧ i.pairLaw a μ) ∧
    ∃ ν, i.chargeLaw ν) ∧
  ∃ s, Joint s
/-- Limits of the repulsive structure factor and attractive pair density. -/
def ScalarClaim (s : ℕ → Box) : Prop :=
  Tendsto (fun j => (s j).q) atTop (𝓝 (R^2)) ∧
  Tendsto (fun j => (s j).p) atTop (𝓝 ((2*R^2/3:ℝ) : ℂ))
/-- Projection moments of all orders and limiting fourth-moment ratio. -/
def MomentClaim (s : ℕ → Box) : Prop :=
  (∀ a, UnitAxis a → ∀ k : ℕ,
    Tendsto (fun j => (s j).moment a (2*k)) atTop (𝓝 (R^(2*k)/(2*k+1:ℝ))) ∧
    Tendsto (fun j => (s j).moment a (2*k+1)) atTop (𝓝 0) ∧
    Tendsto (fun j => (s j).pairMoment a k) atTop
      (𝓝 (if Even k then R^k/(k+1:ℝ) else 0))) ∧
  (∀ k : ℕ, Tendsto (fun j => (s j).chargeMoment k) atTop
    (𝓝 (if Even k then (2*R)^k/(k+1:ℝ) else 0))) ∧
  Tendsto (fun j => (s j).moment (0,0,1) 4 / ((s j).moment (0,0,1) 2)^2)
    atTop (𝓝 (9/5))
/-- Projection and charge laws, allowing either sign at each step. -/
def LawClaim (s : ℕ → Box) : Prop :=
  (∀ a, UnitAxis a → ∀ μ : ℕ → ProbabilityMeasure ℝ,
    (∀ j, (s j).spinLaw a (μ j) ∨ (s j).pairLaw a (μ j)) → IntervalLaw R μ) ∧
  ∀ ν : ℕ → ProbabilityMeasure ℝ, (∀ j, (s j).chargeLaw (ν j)) → IntervalLaw (2*R) ν
/-- Limits of every fixed ordered product for both signs. -/
def MixedClaim (s : ℕ → Box) : Prop :=
  ∀ as : List Axis, Tendsto (fun j => (s j).spinWord as) atTop (𝓝 (surfaceMoment as)) ∧
    Tendsto (fun j => (s j).pairWord as) atTop (𝓝 (surfaceMoment as))
/-- Complete conjunction for all positive even periods and all joint sequences. -/
def Target : Prop :=
  0 < R ∧ 81/10000 ≤ R^2 ∧ 54/10000 ≤ 2*R^2/3 ∧ SpinClaim ∧ FiniteClaim ∧
    ∀ s : ℕ → Box, Joint s → ScalarClaim s ∧ MomentClaim s ∧ LawClaim s ∧ MixedClaim s

end HalfFilled

/-- On even square tori at zero temperature, take the side to infinity and t/U to zero
at arbitrary relative rates. The spin and pseudospin projection laws converge to
the uniform law on the diameter. Ordered products converge to surface moments. -/
theorem HalfFilled.neel_distribution : HalfFilled.Target := by
  sorry
