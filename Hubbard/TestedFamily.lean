module

public import Hubbard.MeshFamily

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Weave
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal Trig
variable {m n j k l d h r L H : ℕ} {σ c ρ ε b a u e : ℝ}
open Real
variable {P Q v x y z : ℝ}
variable {o z : Site L} {p : Plane} {he : Even (L+3)} {s t : Signal.Index}
  {w : Space (Site L)}
variable {ι : Type} [Fintype ι] {E : ι → Edge n L} {B N : ℕ} {F : ι → Space (Site L) → ℝ}

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 405 in
theorem logSize.portfolio {δ h q : ℝ} (hx : logSize n x) (hn : Large n)
    (hδ : 0 < δ) (hδ' : 1 ≤ δ*n) (hb : B ≤ n)
    (hq : 0 < q) (hq' : q ≤ 1) (hl : exp (-(2*x)) ≤ h) (hu : h ≤ exp (-(x/25))) :
    Canonical.Band (pathSize n) ((side n)^2) ((side n)^2*B) (major n)
      q h x 4 (99/100) δ := by
  have h₁ : 1 ≤ n^340 := one_le_pow₀ hn.one
  have h₂ : n^341 ≤ n^400 := Nat.pow_le_pow_right hn.one (by norm_num)
  have h₃ : 4*n^340 ≤ n^341 := by
    rw [show n^341 = n*n^340 from pow_succ' _ 340]
    exact Nat.mul_le_mul_right _ (le_trans (by norm_num) hn.hundred)
  have h₄ : (n:ℝ)^400 ≤ x^(4:ℝ) := by
    rw [show x^(4:ℝ) = x^4 by norm_cast,show (n:ℝ)^400 = ((n:ℝ)^100)^4 from pow_mul _ 100 4]
    exact pow_le_pow_left₀ (by positivity) hx.1 _
  have he : side n ^ 2 = n^340 := (pow_mul n 170 2).symm
  refine ⟨?_,?_,hx.path hn,(exp_pos _).le,?_,hq,hq',hl,hu⟩
  · have hh : 2*(side n^2+1) ≤ n^400 := by omega
    exact le_trans (by exact_mod_cast hh) h₄
  · have hh : side n^2*B ≤ n^400 := by
      rw [he]
      exact (Nat.mul_le_mul_left _ hb).trans (by rw [← pow_succ];exact h₂)
    exact le_trans (by exact_mod_cast hh) h₄
  rw [major,exp_le_exp]
  have hh := pow_le_pow_right₀ hn.real_one (by norm_num : 65 ≤ 100)
  linarith only [mul_le_mul_of_nonneg_left (hh.trans hx.1) hδ.le,
    mul_le_mul_of_nonneg_right hδ' (pow_nonneg (Nat.cast_nonneg n) 64)]

open Fermion IMS IMS.Frame

def Tested (he : Even (L+3)) (n : ℕ) (F : ι → Space (Site L) → ℝ)
    (E : ι → Edge n L) (p : Plane) (x c : ℝ) :=
  ∃ N, 0 < N ∧ ∀ i, (E i).symbol he p x c N (F i)

theorem UniformMesh.family (h : UniformMesh c σ n r) (he : Even (L+3))
    (hL : side n ≤ L+3) (hx : logSize n x) (p : Plane) (E : ι → Edge n L) :
    ∃ F, Tested he n F E p x c := by
  obtain ⟨N,hN,F,hF⟩ := ((eventually_gt_atTop 0).and (symbols h he hL hx p E)).exists
  exact ⟨F,N,hN,hF⟩

theorem Tested.supported (hf : Tested he n F E p x c) :
    Supported (fun i => (E i).sites) F (major n) := by
  obtain ⟨_,_,h⟩ := hf
  exact edge_supported h

omit [Fintype ι] in
theorem Tested.compare (hf : Tested he n F E p x c) (i : ι) (w : Space (Site L))
    (ha : (E i).accepts p c w) : |(E i).delta p w - F i w| ≤ exp (-((n:ℝ)^102)) := by
  obtain ⟨_,_,h⟩ := hf
  exact (h i).2.2 w ha

end Hubbard.Weave
