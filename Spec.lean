module

public import Hubbard.Model
public import Hubbard.ZWindow
public import Hubbard.Weak

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard

/- The specification uses the canonical variational problem in Model, in an
arbitrary ordering of the fermionic modes. No spectral bound or conclusion is
included in Instance or Simultaneous. -/
namespace Problem
open Electron
abbrev Vector3 := ℝ × ℝ × ℝ

def UnitAxis (a : Vector3) : Prop := a.1^2 + a.2.1^2 + a.2.2^2 = 1

/-- Side L+3, hence the even sides start at four. Both vectors minimize over
the entire canonical sector, without a constraint on the spin populations. -/
structure Instance where
  L : ℕ
  even : Even (L+3)
  o : Electron.Ordering (Site L)
  t : ℝ
  u : ℝ
  ht : 0 < t
  hu : 0 < u
  v : Ket (Site L)
  w : Ket (Site L)
  rep : Ground (squareBox even) o t u v
  att : Ground (squareBox even) o t (-u) w

namespace Instance
variable (s : Instance)

abbrev G := squareBox s.even
abbrev side := s.L + 3
abbrev ratio := s.t / s.u
def qV := q s.G s.o s.v
def pV := p s.o s.w
def spin (a : Vector3) := along s.G s.o a
def pairDensity (a : Vector3) := (a.1:ℂ) • pseudoX s.o + (a.2.1:ℂ) • pseudoY s.o +
  (a.2.2:ℂ) • pseudoZ s.G s.o
def staggeredCharge := charge s.G s.o
def repMoment (a : Vector3) (k : ℕ) := moment s.v (s.spin a) k
def attMoment (a : Vector3) (k : ℕ) := moment s.w (s.pairDensity a) k
def chargeMoment (k : ℕ) := moment s.w s.staggeredCharge k
def product (as : List Vector3) := ev s.v (as.map s.spin).prod
def pseudoProduct (as : List Vector3) := ev s.w (as.map s.pairDensity).prod

end Instance

/-- A spectral law is the pushforward of the squared amplitudes in an
orthonormal eigenbasis. In particular existence of the law is a separate claim. -/
def Spectral {M : Type} [Fintype M] (ψ : Wave M) (A : Op M) (μ : ProbabilityMeasure ℝ) : Prop :=
  ∃ (U : Op M) (v : Config M → ℝ) (hn : mass (U *ᵥ ψ) = 1), IsGate U ∧
    A = act U (Matrix.diagonal (fun σ => (v σ:ℂ))) ∧
    μ = (Law.ofWeights (fun σ => ‖(U *ᵥ ψ) σ‖^2) (fun _ => sq_nonneg _) hn).measure v

def Simultaneous (s : ℕ → Instance) : Prop :=
  Tendsto (fun n => (s n).side) atTop atTop ∧ Tendsto (fun n => (s n).ratio) atTop (𝓝 0)

def Numerical : Prop := 81/10000 ≤ R^2 ∧ 54/10000 ≤ 2*R^2/3 ∧ 0 < R

def Classification : Prop :=
  (∃ ω, SymMin ω) ∧
  (∀ ω, SymMin ω → HeisMin ω) ∧
  (∀ ω, HeisMin ω → Isotropic ω →
    (∃ μ, Spectrum (xx ω 0) μ) ∧
    (∀ μ : Measure Brillouin, Spectrum (xx ω 0) μ →
      μ.real Set.univ = 1/4 ∧ μ.real {Q} = R^2/3) ∧
    ∀ k, Tendsto (fun n => ZWindow.moment ω (XY.Square.square n) k)
      atTop (𝓝 (unifMoment R k))) ∧
  weights = {R^2/3} ∧ gammaLower = R^2/3 ∧ gammaUpper = R^2/3


def Realized : Prop :=
  (∀ (L : ℕ) (he : Even (L+3)) (o : Electron.Ordering (Site L)) (t u : ℝ),
    ∃ ψ, Ground (squareBox he) o t u ψ) ∧
  ∃ s, Simultaneous s

def FiniteIdentities : Prop :=
  ∀ s : Instance,
    Singlet s.o s.v ∧ Singlet s.o s.w ∧
    (∀ v, Ground s.G s.o s.t s.u v → ∃ z : ℂ, v = z • s.v) ∧
    (∀ w, Ground s.G s.o s.t (-s.u) w → ∃ z : ℂ, w = z • s.w) ∧
    s.pV = 2/3 * s.qV ∧
    (∀ as, s.pseudoProduct as = s.product as) ∧
    (∀ a, UnitAxis a → ∃ μ,
        Spectral s.v (s.spin a) μ ∧ Spectral s.w (s.pairDensity a) μ) ∧
    ∃ ν, Spectral s.w s.staggeredCharge ν

/-- All linear projections of the radius-R vector have the moments of
normalized Lebesgue measure on [-R,R]. This characterizes the rotation invariant
law by polarization and polynomial approximation on the compact sphere. -/
def projection (a : Vector3) (d : XY.Square.Direction) : ℝ :=
  a.1 * (R * d.val.1.re) + a.2.1 * (R * d.val.1.im) + a.2.2 * (R * d.val.2)

def IsSphere (p : ProbabilityMeasure XY.Square.Direction) : Prop :=
  ∀ a, UnitAxis a → ∀ k : ℕ,
    (∫ d, (projection a d)^k ∂(p : Measure XY.Square.Direction)) = unifMoment R k

def integral (p : ProbabilityMeasure XY.Square.Direction) (as : List Vector3) : ℂ :=
  ((∫ d, (as.map fun a => projection a d).prod ∂(p : Measure XY.Square.Direction) : ℝ) : ℂ)

def MixedLimits (p : ProbabilityMeasure XY.Square.Direction) (s : ℕ → Instance) : Prop :=
  ∀ as : List Vector3, Tendsto (fun n => (s n).product as) atTop (𝓝 (integral p as)) ∧
    Tendsto (fun n => (s n).pseudoProduct as) atTop (𝓝 (integral p as))

def ScalarTargets (s : ℕ → Instance) : Prop :=
  Tendsto (fun n => (s n).qV) atTop (𝓝 (R^2)) ∧
  Tendsto (fun n => (s n).pV) atTop (𝓝 (2*R^2/3))

def MomentTargets (s : ℕ → Instance) : Prop :=
  (∀ a, UnitAxis a → ∀ k : ℕ,
    Tendsto (fun n => (s n).repMoment a (2*k)) atTop (𝓝 (R^(2*k)/(2*k+1:ℝ))) ∧
    Tendsto (fun n => (s n).repMoment a (2*k+1)) atTop (𝓝 0) ∧
    Tendsto (fun n => (s n).attMoment a k) atTop (𝓝 (unifMoment R k))) ∧
  (∀ k : ℕ, Tendsto (fun n => (s n).chargeMoment k) atTop (𝓝 (unifMoment (2*R) k))) ∧
  Tendsto (fun n => (s n).repMoment (0,0,1) 4 / (s n).repMoment (0,0,1) 2 ^ 2)
    atTop (𝓝 (9/5))

def DistributionTargets (s : ℕ → Instance) (hr : 0 < R) : Prop :=
  (∀ (a : Vector3), UnitAxis a → ∀ μ : ℕ → ProbabilityMeasure ℝ,
    ((∀ n, Spectral (s n).v ((s n).spin a) (μ n)) ∨
      (∀ n, Spectral (s n).w ((s n).pairDensity a) (μ n))) →
      Tendsto μ atTop (𝓝 (Weak.uniform R hr))) ∧
  (∀ ν : ℕ → ProbabilityMeasure ℝ, (∀ n, Spectral (s n).w (s n).staggeredCharge (ν n)) →
    Tendsto ν atTop (𝓝 (Weak.uniform (2*R) (mul_pos (by norm_num) hr))))

def Comparison : Prop := ∀ s : ℕ → Instance, Simultaneous s →
  3 * gammaLower ≤ liminf (fun n => (s n).qV) atTop ∧
  limsup (fun n => (s n).qV) atTop ≤ 3 * gammaUpper

def LimitTargets (domain : (ℕ → Instance) → Prop) : Prop :=
  ∃ (hr : 0 < R) (p : ProbabilityMeasure XY.Square.Direction), IsSphere p ∧
    ∀ s : ℕ → Instance, domain s →
      ScalarTargets s ∧ MomentTargets s ∧ DistributionTargets s hr ∧ MixedLimits p s

def Complete : Prop :=
  Realized ∧ FiniteIdentities ∧ Classification ∧ Numerical ∧
    Comparison ∧ LimitTargets Simultaneous

end Problem
end Hubbard
