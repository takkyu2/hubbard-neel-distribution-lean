module

public import Hubbard.Extrapolation

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace

namespace Hubbard.Motion

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def transport (A : B) (s : ℂ) (V : B) : B := U A s * V * U A (-s)

theorem transport_le [NormOneClass B] {A : B} {C K : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K)
    {L : List B} (h : ∀ V ∈ L, Growth A V C K) {N : ℕ} (hl : L.length = 2*N)
    {s z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hw : (‖s‖+3*N*r)*K ≤ 1/2)
    (hr : 2*C*r ≤ 1/2) : ‖transport A s (centered A L N z)‖ ≤ 2^(2*N) := by
  have he : transport A s (centered A L N z) = relative A L (s+ -(N*z)) z := by
    unfold transport centered relative
    rw [hl,Nat.cast_mul,Nat.cast_ofNat,show -((s+ -((N:ℂ)*z))+2*N*z) = -(N*z)+ -s by ring,
      U_add A s,U_add A (-(N*z))]
    simp only [mul_assoc]
  rw [he,← hl]
  apply relative_le hc hk h
  · apply le_trans _ hw
    apply mul_le_mul_of_nonneg_right _ hk
    have hp := norm_add_le s (-((N:ℂ)*z))
    rw [norm_neg,norm_mul,Complex.norm_natCast] at hp
    rw [hl,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [hp,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg N)]
  exact le_trans (mul_le_mul_of_nonneg_left hz (by positivity)) hr

end Hubbard.Motion

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record


open Support Mesh Current Motion
namespace Test

variable {n N k : ℕ} {L : ℕ} (he : Even (L+3)) (t u e : ℝ)

theorem transport_disk {F : Test (Site L) (2*N)} (h : F.Sparse) {r : ℝ} {s : ℂ}
    (hr : (‖s‖+3*N*r)*rate t u ≤ 1/2) (hu : 4*|u| * r ≤ 1/2) :
    Mesh.Disk (fun z => transport (-generator (squareBox he) t u e) s
      (response (squareBox he) t u e F z)) r (F.variation*2^(2*N)) := by
  constructor
  · have hd : Differentiable ℂ (response (squareBox he) t u e F) :=
      Differentiable.fun_sum (fun i _ => (differentiable_const (F.coeff i:ℂ)).smul
        (centered_entire _ _ _))
    exact (hd.const_mul _).mul_const _
  intro z hz
  rw [transport,response,Finset.mul_sum,Finset.sum_mul,variation,Finset.sum_mul]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_smul_comm,smul_mul_assoc,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (transport_le (by positivity : 0 ≤ 2*|u|)
    (rate_nonneg t u) (h.bounds he t u e i) (offsets_length _ _) hz.le hr
    (by linarith only [hu])) (abs_nonneg _)

theorem transport_quantify {Ω : Set (Site L)} {P : Operator (Site L)} {b r d τ : ℝ}
    (hu : 0 < u) (h : Cost (generators (squareBox he) t u e) Ω P N k b)
    {s : ℂ} (hr : 0 < r) (hk : (‖s‖+3*N*r)*rate t u ≤ 1/2) (hc : 4*|u| * r ≤ 1/2)
    (ht : 0 < τ) (hd : τ < d) (hn : (n:ℝ)*d < r) :
    ∃ (F : Test (Site L) (2*N*n)) (Q : Operator (Site L)), F.Local Ω ∧
      F.variation ≤ 2^n/τ^(N+k)*(b*(4/u)^N) ∧
      F.output (squareBox he) t u e τ =
        frame (-generator (squareBox he) t u e) (N*n*τ) Q ∧
      ‖transport (-generator (squareBox he) t u e) s (P-Q)‖ ≤
        b*(4/u)^N * 2^(2*N) / r^(N+k) * (2*τ/d)^n := by
  obtain ⟨F,g,hF,hs,hv,hg,hf⟩ := raw (squareBox he) t u e hu h
  let A := -generator (squareBox he) t u e
  let G := fun x : ℝ => frame A (-(N*x)) (g x)
  have ha := expand_raw (squareBox he) t u e hf
  have hw := transport_disk he t u e hs hk hc
  have hl : Tendsto (fun x => transport A s (G x)) (𝓝[≠] (0:ℝ)) (𝓝 (transport A s P)) :=
    ((frame_lim hg A N).const_mul _).mul_const _
  have hx (x : ℝ) (h₀ : x ≠ 0) :
      transport A s (response (squareBox he) t u e F x) =
      (x:ℂ)^(N+k) • transport A s (G x) := by
    rw [ha _ h₀,transport,mul_smul_comm,smul_mul_assoc]
    rfl
  have hy := Mesh.recover hr hl (N+k) hw hx ht hd hn
  refine ⟨F.estimate (N+k) n τ,_,hF.estimate _ _ _,?_,
    out_estimate (squareBox he) t u e ha n ht,?_⟩
  · exact (var_estimate _ _ _ ht).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have hd0 := ht.trans hd
  simp only [transport,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,
    ← Int.cast_smul_eq_zsmul ℂ,mul_smul_comm,smul_mul_assoc] at hy ⊢
  exact hy.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hv (by positivity)) (by positivity)) (by positivity))

end Test
end Record
end Hubbard.Electron
