module

public import Hubbard.MeanCharge

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations IMS IMS.Frame
variable {X ι κ : Type} [Fintype ι] {l l' : ι → Space X → ℝ} {s : Space X → ℝ}
    {Y : ι → Finset X} {a : ι → ℝ} {B H W b C : ℝ} {S : Finset X}
    {D : κ → Space X → ℝ} {A A' : Finset ι} {U : Finset κ} {M : ι → Finset κ}
    {r : Space X}
variable [Fintype X] {ν : Measure (Space X)} [IsProbabilityMeasure ν]
    {I : Config ι → Finset κ}
open Real
variable {K x h α β : ℝ} {P : Finset ι → ℝ}

def Admissible (x h : ℝ) : Prop := exp (-(2*x)) ≤ h ∧ h ≤ exp (-(x/25))

theorem Admissible.pos (hh : Admissible x h) : 0 < h := (exp_pos _).trans_le hh.1

theorem stageCost_mono {N N' P P' : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hh : 0 < h)
    (W : ℝ) (hN : N ≤ N') (hP : P ≤ P') :
    stageCost K C h W N P ≤ stageCost K C h W N' P' :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left hN (by positivity))
    (div_le_div_of_nonneg_right hP hh.le))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (sq_nonneg _)) (by positivity))

structure Stages (ν : Measure (Space X)) (l : ι → Space X → ℝ) (D : κ → Space X → ℝ)
    (x K C W : ℝ) (P : Finset ι → ℝ) : Prop where
  cl : ∀ i, Continuous (l i)
  cd : ∀ z, Continuous (D z)
  read : ∀ A h, Admissible x h → ∀ (I : Config ι → Finset κ) (N : ℝ),
    (∫ r, area (react A l) I r ∂ν) ≤ N →
    |∫ r, tests (react A l) I D r ∂ν| ≤ stageCost K C h W N (P A)

variable [DecidableEq κ] [DecidableEq ι]

def kept (ν : Measure (Space X)) (l : ι → Space X → ℝ) (D : κ → Space X → ℝ) (U : Finset κ)
    (M : ι → Finset κ) (A : Finset ι) := ∫ r, tests l (survive U M A) D r ∂ν

omit [DecidableEq ι] in
theorem Stages.initial (g : Stages ν l D x K C W P) (hh : Admissible x h) (U : Finset κ)
    (M : ι → Finset κ) (A : Finset ι) :
    |kept ν l D U M A| ≤ stageCost K C h W U.card (P A) := by
  have hc := g.read A h hh _ _ (survive_mean g.cl U M A)
  unfold kept
  have he : tests l (survive U M A) D = tests (react A l) (survive U M A) D :=
    funext fun r => (tests_survive U M D (react_eq l r)).symm
  rwa [he]

theorem Stages.step (g : Stages ν l D x K C W P) (hh : Admissible x h) (U : Finset κ)
    (M : ι → Finset κ) (ha : A ⊆ A') :
    |kept ν l D U M A - kept ν l D U M A'| ≤
      stageCost K C h W (volume ν M l (A' \ A)) (P A') := by
  have hc := g.read A' h hh _ _ (removed_mean g.cl U M A A')
  unfold kept
  rw [← integral_sub (int_tests g.cl g.cd _) (int_tests g.cl g.cd _)]
  simp_rw [← tests_removed U M D ha (react_eq l _)]
  exact hc

theorem Stages.total (g : Stages ν l D x K C W P) (U : Finset κ) (M : ι → Finset κ)
    (F : ℕ → Finset ι) (h : ℕ → ℝ) (q : ℕ) (E : ℝ)
    (hh : ∀ i ≤ q, Admissible x (h i))
    (h₀ : stageCost K C (h 0) W U.card (P (F 0)) ≤ E)
    (hs : ∀ i < q, F i ⊆ F (i+1) ∧
      stageCost K C (h (i+1)) W (volume ν M l (F (i+1) \ F i)) (P (F (i+1))) ≤ E) :
    |kept ν l D U M (F q)| ≤ ((q:ℝ)+1)*E := by
  induction q with
  | zero => simpa using (g.initial (hh 0 le_rfl) U M (F 0)).trans h₀
  | succ q ih =>
    have hp := ih (fun i hi => hh i (by omega)) (fun i hi => hs i (by omega))
    obtain ⟨ha,hc⟩ := hs q (by omega)
    have ht := (g.step (hh _ le_rfl) U M ha).trans hc
    rw [abs_sub_comm] at ht
    have hb := abs_sub_le (kept ν l D U M (F (q+1))) (kept ν l D U M (F q)) 0
    rw [sub_zero,sub_zero] at hb
    push_cast
    linarith only [hb,hp,ht]

end Readout
end Hubbard.Electron
