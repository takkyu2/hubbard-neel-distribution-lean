module

public import Hubbard.ReadBudget

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)
    {i j k : X} {p : ProbabilityMeasure Axis} {A : Operator X}

open IMS IMS.Frame
variable {ι : Type} [Fintype ι] {l : ι → Space X → ℝ} {s : Space X → ℝ}
    {Y : ι → Finset X} {a : ι → ℝ} {B H₀ b : ℝ} {S : Finset X}

def price (S : Finset X) (b B H : ℝ) (Y : ι → Finset X) (a : ι → ℝ)
    (s : Space X → ℝ) (l : ι → Space X → ℝ) (r : Space X) :=
  (16384*b^2*S.card + penalty B H * fee Y a l r) * Real.exp (s r)

omit [Fintype X] in
@[fun_prop] theorem price_cont (S : Finset X) (b B H : ℝ) (Y : ι → Finset X) (a : ι → ℝ)
    (hs : Continuous s) (hl : ∀ j, Continuous (l j)) :
    Continuous (price S b B H Y a s l) := by
  unfold price;fun_prop

theorem total_mass {v : Ket X} (hu : Mixed.Uniform p) (hv : mass v = 1)
    (hp : MeasurePreserving opposite (ref p) (ref p))
    (hs : Continuous s) (hl : ∀ j, Continuous (l j)) :
    (∑ σ, ∫ r, mass (ray G o v (rayWeight s l σ) r) ∂base X p) =
      ∫ r, Real.exp (s r) ∂outcomes G o v p := by
  let := prob_outcomes G o v hu hv
  simp_rw [fun σ => ray_integral G o v hp (rayWeight_cont hs hl σ)]
  rw [← integral_finsetSum _ (fun σ _ => (show Continuous (fun x => rayWeight s l σ x ^ 2) from (rayWeight_cont hs hl σ).pow 2).integrable_of_hasCompactSupport
    (.of_compactSpace _))]
  simp_rw [rayWeight_total]

variable {L : ℕ} {he : Even (L+3)} {φ : Ket (Site L)} {t u : ℝ}
    {S₀ : Finset (Site L)} {s₀ : Space (Site L) → ℝ}
    {Y₀ : ι → Finset (Site L)} {l₀ : ι → Space (Site L) → ℝ}
local notation "Λ" => squareBox he
local notation "Ω" => spinOrder (Site L)

theorem point_energy (hu : 0 < u) (h : Ground Λ Ω t u φ) (hs : Slope Λ S₀ s₀ b)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hl : Cost Λ Y₀ a l₀ B H₀) (r : Space (Site L)) :
    ∑ σ, drift Λ Ω φ t u (energy Λ Ω t u φ) (rayWeight s₀ l₀ σ) r ≤
      (t^2/u) * empirical Λ Ω φ (price S₀ b B H₀ Y₀ a s₀ l₀) r := by
  have hh := ((binaryFrame Λ Ω r).tilted_flags hu h (hs.pull r) hb hb' (hl.pull r)).2
  unfold empirical price
  simp only [mul_assoc _ (Real.exp _) _]
  exact hh

theorem total_energy (hp : MeasurePreserving opposite (ref p) (ref p))
    (hu : 0 < u) (h : Ground Λ Ω t u φ) (hs : Slope Λ S₀ s₀ b)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hl : Cost Λ Y₀ a l₀ B H₀)
    (cs : Continuous s₀) (cl : ∀ j, Continuous (l₀ j)) :
    (∑ σ, ∫ r, drift Λ Ω φ t u (energy Λ Ω t u φ) (rayWeight s₀ l₀ σ) r ∂base (Site L) p) ≤
      (t^2/u) * ∫ r, price S₀ b B H₀ Y₀ a s₀ l₀ r ∂outcomes Λ Ω φ p := by
  have cf σ := drift_cont Λ Ω φ t u (energy Λ Ω t u φ) (rayWeight_cont cs cl σ)
  have cg := price_cont S₀ b B H₀ Y₀ a cs cl
  rw [← integral_finsetSum _ (fun σ _ => (cf σ).integrable_of_hasCompactSupport
      (.of_compactSpace _)),← empirical_integral Λ Ω φ hp cg,← integral_const_mul]
  exact integral_mono ((continuous_finsetSum _ fun σ _ => cf σ).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((continuous_const.mul (empirical_cont Λ Ω φ cg)).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (point_energy hu h hs hb hb' hl)

end Readout
end Hubbard.Electron
