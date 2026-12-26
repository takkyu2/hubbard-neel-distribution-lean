module

public import Hubbard.Fixed
public import Hubbard.Rows

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

def Successive (F : ℕ → ℕ → ℝ) (r : ℝ) : Prop :=
  ∃ v : ℕ → ℝ, (∀ n, Tendsto (F n) atTop (𝓝 (v n))) ∧ Tendsto v atTop (𝓝 r)

theorem Successive.scale {F : ℕ → ℕ → ℝ} {r : ℝ} (h : Successive F r) (c : ℝ) :
    Successive (fun n m => c * F n m) (c*r) := by
  obtain ⟨v,hv,ht⟩ := h
  exact ⟨fun n => c*v n,fun n => (hv n).const_mul c,ht.const_mul c⟩

namespace Rows

variable {s : ℕ → ℕ → Sample} {l : ℕ → ℕ} (h : Rows s l)

include h

theorem even (n : ℕ) : Even (l n+3) := by rw [← h.side n 0]; exact (s n 0).even

theorem inner (n k : ℕ) : ∃ v, Tendsto (fun m => (s n m).M k) atTop (𝓝 v) := by
  obtain ⟨φ,hφ⟩ := Reference.exists_ground (h.even n)
  exact ⟨_,Reference.fixed (h.even n) (h.side n) (h.small n) φ hφ k⟩

theorem successive (k : ℕ) :
    Successive (fun n m => (s n m).M k) (unifMoment R k) := by
  choose v hv using fun n => h.inner n k
  refine ⟨v,hv,(h.moments k).1.congr ?_⟩
  exact fun n => (hv n).liminf_eq

theorem successive_q : Successive (fun n m => (s n m).Q) (R^2) := by
  have ht := (h.successive 2).scale 3
  norm_num [unifMoment] at ht
  rw [show 3*(R^2/3) = R^2 by ring] at ht
  simpa only [Sample.Q_eq] using ht

theorem successive_p (w : ∀ n m, (s n m).Attractive) :
    Successive (fun n m => (s n m).P (w n m)) (2*R^2/3) := by
  rw [show 2 * R^2 / 3 = 2/3 * R^2 by ring]
  simp only [Sample.pair]
  exact h.successive_q.scale (2/3)

end Rows
end Hubbard
