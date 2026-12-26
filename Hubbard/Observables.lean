module

public import Hubbard.Fast
public import Hubbard.Flat
public import Hubbard.Mixed

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

namespace MomentsOf
variable {s : ℕ → Sample} (h : MomentsOf s) {a : ℝ × ℝ × ℝ}

include h

theorem scalar : Tendsto (fun n => (s n).Q) atTop (𝓝 (R^2)) := by
  have ht := (h 2).const_mul 3
  norm_num [unifMoment] at ht
  rw [show 3*(R^2/3) = R^2 by ring] at ht
  exact ht.congr fun n => (s n).Q_eq.symm

theorem pair (w : ∀ n, (s n).Attractive) :
    Tendsto (fun n => (s n).P (w n)) atTop (𝓝 (2*R^2/3)) := by
  rw [show 2 * R^2 / 3 = 2/3 * R^2 by ring]
  exact (h.scalar.const_mul (2/3)).congr fun n => ((s n).pair (w n)).symm

theorem component (ha : Direction a) (k : ℕ) :
    Tendsto (fun n => (s n).component a k) atTop (𝓝 (unifMoment R k)) :=
  (h k).congr fun n => ((s n).component_eq ha k).symm

theorem pseudo (w : ∀ n, (s n).Attractive) (ha : Direction a) (k : ℕ) :
    Tendsto (fun n => Electron.moment (w n).val ((s n).B a) k) atTop (𝓝 (unifMoment R k)) :=
  (h.component ha k).congr fun n =>
    (Electron.Square.pseudo (s n).gs (w n).2 (s n).ht (s n).hu a k).symm

theorem cdw (w : ∀ n, (s n).Attractive) (k : ℕ) :
    Tendsto (fun n => Electron.moment (w n).val (charge (s n).G (s n).o) k) atTop
      (𝓝 (unifMoment (2*R) k)) := by
  have ht := (h k).const_mul (2^k)
  rw [GlobalMoments.scaled] at ht
  exact ht.congr fun n => (Electron.Square.cdw (s n).gs (w n).2 (s n).ht (s n).hu k).symm

theorem ratio (hr : 0 < R) :
    Tendsto (fun n => (s n).M 4 / ((s n).M 2)^2) atTop (𝓝 (9/5)) :=
  moment_ratio (M:=fun n => (s n).M) (pow_pos hr 2) h

theorem weak :
    Tendsto (fun n => (s n).μ) atTop (𝓝 (Weak.flat R)) := by
  apply Weak.distribution_flat (ρ:=fun n => born (s n).v (s n).gs.1)
    (v:=fun n => zValue (s n).G) radius_nonneg radius_bound (fun _ σ => zValue_bound _ σ)
  exact fun k => (h k).congr fun n => zmoment _ _ _ (s n).gs.1 k

theorem weak_cdw : Tendsto (fun n => (s n).ν) atTop (𝓝 (Weak.flat (2*R))) := by
  apply Weak.distribution_flat (ρ:=fun n => born (s n).v (s n).gs.1)
    (v:=fun n σ => 2 * zValue (s n).G σ) (c:=1) (by linarith [radius_nonneg])
    (by linarith [radius_bound]) ?_
  · intro k
    have ht := (h k).const_mul (2^k)
    rw [GlobalMoments.scaled] at ht
    apply ht.congr
    intro n
    simp only [mul_pow,Law.mul,Sample.M,zmoment _ _ _ (s n).gs.1]
    rfl
  intro n σ
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [zValue_bound (s n).G σ]

theorem measured (ha : Direction a) {μ : ℕ → ProbabilityMeasure ℝ}
    (hm : ∀ n, Measured (s n).v ((s n).A a) (μ n)) :
    Tendsto μ atTop (𝓝 (Weak.flat R)) :=
  h.weak.congr fun n => ((s n).read_component ha).unique (hm n)

theorem measured_pseudo (w : ∀ n, (s n).Attractive) (ha : Direction a)
    {μ : ℕ → ProbabilityMeasure ℝ}
    (hm : ∀ n, Measured (w n).val ((s n).B a) (μ n)) :
    Tendsto μ atTop (𝓝 (Weak.flat R)) :=
  h.weak.congr fun n => ((s n).read_pseudo (w n) ha).unique (hm n)

theorem measured_cdw (w : ∀ n, (s n).Attractive) {μ : ℕ → ProbabilityMeasure ℝ}
    (hm : ∀ n, Measured (w n).val (charge (s n).G (s n).o) (μ n)) :
    Tendsto μ atTop (𝓝 (Weak.flat (2*R))) :=
  h.weak_cdw.congr fun n => ((s n).read_cdw (w n)).unique (hm n)

open Mixed
variable {p : ProbabilityMeasure XY.Square.Direction}

theorem ordered (hs : Strong s) (hp : Uniform p) (v : List V3) :
    Tendsto (fun n => quantum (s n) v) atTop (𝓝 (sphere p v : ℂ)) :=
  ordered_of hp hs h v

theorem ordered_pseudo (hs : Strong s) (hp : Uniform p) (w : ∀ n, (s n).Attractive)
    (v : List V3) :
    Tendsto (fun n => Mixed.pseudo (s n) (w n) v) atTop (𝓝 (sphere p v : ℂ)) :=
  (h.ordered hs hp v).congr fun n => (pseudo_exact (s n) (w n) v).symm

end MomentsOf
end Hubbard
