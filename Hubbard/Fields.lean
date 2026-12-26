module

public import Hubbard.Born

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I]

theorem avg_switch {Ω : Type} (ρ : Law Ω) (f : Ω → I → ℝ) :
    ρ.E (fun σ => Window.avg (f σ)) = Window.avg (fun i => ρ.E fun σ => f σ i) := by
  have he : (fun σ => Window.avg (f σ)) = (Fintype.card I:ℝ)⁻¹ • ∑ i, (fun σ => f σ i) := by
    funext σ
    rw [Window.avg_eq,div_eq_inv_mul,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  rw [he,map_smul,map_sum,smul_eq_mul,Window.avg_eq,div_eq_inv_mul]

namespace Electron

def zLinear (f : I → X) (a : I → ℝ) (σ : Config (Mode X)) : ℝ :=
  Window.avg (fun i => a i * zSite σ (f i))

theorem linear_read (o : Ordering X) (f : I → X) (a : I → ℝ) :
    read (zLinear f a) = (size I)⁻¹ • ∑ i, (a i:ℂ) • sz o (f i) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  simp only [Matrix.smul_mulVec,Matrix.sum_mulVec,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,sz_action,read_action,zLinear,Window.avg_eq,div_eq_inv_mul,size,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,
    ← mul_assoc,← Finset.sum_mul]

theorem flip_z (o : Ordering X) (i : X) :
    act (Flow.U (meridian o) Real.pi) (sz o i) = -sz o i := by
  rw [Flow.plane (meridian_adj _) (meridian_z o i) (meridian_x o i)]
  simp

theorem flip_read (o : Ordering X) (f : I → X) (a : I → ℝ) :
    act (Flow.U (meridian o) Real.pi) (read (zLinear f a)) =
      read (fun σ => -zLinear f a σ) := by
  have he : read (fun σ => -zLinear f a σ) = -read (zLinear f a) := by
    simpa using (read_scale (-1) (zLinear f a)).symm
  rw [he,linear_read o,act_smul,act_sum]
  simp only [act_smul,flip_z,smul_neg,Finset.sum_neg_distrib]

theorem Singlet.sign_linear {o : Ordering X} {ψ : Ket X} (h : Singlet o ψ) (hn : mass ψ = 1)
    (f : I → X) (a : I → ℝ) {s : ℝ} (hs : s*s = 1) (k : ℕ) :
    (born ψ hn).E (fun σ => (s * zLinear f a σ)^k) = (born ψ hn).E (fun σ => (zLinear f a σ)^k) := by
  rcases mul_self_eq_one_iff.mp hs with rfl|rfl
  · simp
  have he := Gate.mean (Flow.gate (meridian_adj o) Real.pi) (read (zLinear f a)) ψ k
  rw [Flow.fixes h.meridian,flip_read,read_pow,read_pow,read_ev _ _ hn,read_ev _ _ hn] at he
  simpa only [neg_one_mul] using Complex.ofReal_injective he.symm

def bitZ (σ : Config (Mode X)) (i : X) : ℝ := (if σ (i,true) then 1 else 0) - 1/2

def defect (σ : Config (Mode X)) (i : X) : ℝ := if σ (i,true) = σ (i,false) then 1 else 0

omit [Fintype X] in
theorem bitZ_abs (σ : Config (Mode X)) (i : X) : |bitZ σ i| = 1/2 := by
  cases h : σ (i,true) <;> norm_num [bitZ,h]

omit [Fintype X] in
theorem defect_distance (σ : Config (Mode X)) (i : X) :
    |bitZ σ i - zSite σ i| = defect σ i / 2 := by
  cases h : σ (i,true) <;> cases j : σ (i,false) <;> norm_num [bitZ,zSite,defect,h,j]

omit [Fintype X] in
theorem defect_nn (σ : Config (Mode X)) (i : X) : 0 ≤ defect σ i := by
  unfold defect; split <;> norm_num

end Electron
end Hubbard
