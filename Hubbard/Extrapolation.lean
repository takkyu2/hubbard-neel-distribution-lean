module

public import Hubbard.Dressing

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

open Support Mesh Current
namespace Test

variable {n N k : ℕ}

/-- The insertion at time zero, transported equal distances on the two sides. -/
def frame (A : Operator X) (s : ℝ) (B : Operator X) := Flow.U A s * B * Flow.U A s

theorem frame_add (A : Operator X) (x y : ℝ) (B : Operator X) :
    frame A x (frame A y B) = frame A (x+y) B := by
  have he : Flow.U A y * Flow.U A x = Flow.U A (x+y) := by rw [← U_add,add_comm]
  simp only [frame,mul_assoc,he]
  rw [U_add,mul_assoc]

theorem frame_smul (A : Operator X) (s : ℝ) (B : Operator X) (c : ℂ) :
    frame A s (c • B) = c • frame A s B := by
  rw [frame,mul_smul_comm,smul_mul_assoc,frame]

theorem frame_lim {g : ℝ → Operator X} {P : Operator X} (h : Tendsto g (𝓝[≠] (0:ℝ)) (𝓝 P))
    (A : Operator X) (N : ℕ) :
    Tendsto (fun τ => frame A (-(N*τ)) (g τ)) (𝓝[≠] (0:ℝ)) (𝓝 P) := by
  have hc : Continuous (fun τ : ℝ => Flow.U A (-(N*τ))) := (U_cont A).comp (by fun_prop :
    Continuous (fun τ : ℝ => -(N*τ)))
  have hl := hc.continuousWithinAt (s:=({0}ᶜ : Set ℝ)) (x:=0)
  simpa only [frame,mul_zero,neg_zero,Flow.zero,one_mul,mul_one] using! ((show Tendsto _ _ _
    from hl).mul h).mul hl

theorem frame_le {A : Operator X} (ha : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s)
    (P Q : Operator X) : ‖frame (-A) s P - frame (-A) s Q‖ ≤ ‖P-Q‖ := by
  have hg := contraction_time ha hs
  rw [frame,frame,← sub_mul,← mul_sub]
  exact (Bound.mul (Bound.mul hg le_rfl) hg).trans_eq (by ring)

def amplitude (k n : ℕ) (τ : ℝ) (j : Fin n) : ℝ :=
  (weight n j:ℝ) / (point j τ)^k

def estimate (k n : ℕ) (τ : ℝ) (F : Test X (2*N)) : Test X (2*N*n) :=
  blend (amplitude k n τ) (fun j => F.sample j)

omit [Fintype X] in
theorem Local.estimate {Ω : Set X} {F : Test X (2*N)} (h : F.Local Ω) (k n : ℕ) (τ : ℝ) :
    (F.estimate k n τ).Local Ω := by
  intro i
  exact h.sample i.1 i.2

omit [Fintype X] in
theorem var_estimate (F : Test X (2*N)) (k n : ℕ) {τ : ℝ} (ht : 0 < τ) :
    (F.estimate k n τ).variation ≤ 2^n/τ^k*F.variation := by
  have hF : 0 ≤ F.variation := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [estimate,var_blend,var_sample,← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hF
  apply le_trans _ (div_le_div_of_nonneg_right (Mesh.total n) (by positivity : 0 ≤ τ^k))
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have hp := point_lower ht.le j
  rw [amplitude,abs_div,abs_of_pos (pow_pos (ht.trans_le hp) k)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (pow_le_pow_left₀ ht.le hp k)

omit [Fintype X] in
theorem coefficient {τ : ℝ} (ht : 0 < τ) (j : Fin n) (B : Operator X) :
    (amplitude k n τ j:ℂ) • ((point j τ:ℂ)^k • B) = weight n j • B := by
  have hp := (ht.trans_le (point_lower ht.le j)).ne'
  rw [← Int.cast_smul_eq_zsmul ℂ,smul_smul,amplitude,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_intCast,div_mul_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp))]

variable (G : Lattice X) (t u e : ℝ)

theorem sample_response (F : Test X (2*N)) (j : Fin n) (τ : ℝ) :
    (F.sample j).output G t u e τ =
      frame (-generator G t u e) (N*n*τ) (response G t u e F (point j τ)) := by
  rw [out_sample,response_real]
  let A := -generator G t u e
  change _ = frame A _ (frame A _ _)
  rw [frame_add]
  rfl

theorem out_estimate {F : Test X (2*N)} {g : ℝ → Operator X}
    (hf : ∀ x : ℝ, x ≠ 0 → response G t u e F x = (x:ℂ)^k • g x)
    (n : ℕ) {τ : ℝ} (ht : 0 < τ) :
    (F.estimate k n τ).output G t u e τ =
      frame (-generator G t u e) (N*n*τ) (∑ j : Fin n, weight n j • g (point j τ)) := by
  rw [estimate,out_blend]
  conv => rhs; unfold frame; rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sample_response,hf _ (ht.trans_le (point_lower ht.le j)).ne',
    frame_smul,coefficient ht]
  simp only [frame,← Int.cast_smul_eq_zsmul ℂ,mul_smul_comm,smul_mul_assoc]

theorem expand_raw {F : Test X (2*N)} {g : ℝ → Operator X}
    (hf : ∀ x : ℝ, x ≠ 0 → F.output G t u e x = (x:ℂ)^k • g x) (x : ℝ) (hx : x ≠ 0) :
    response G t u e F x = (x:ℂ)^k • frame (-generator G t u e) (-(N*x)) (g x) := by
  rw [response_real,hf x hx,← frame_smul]
  rfl

variable {L : ℕ} (he : Even (L+3))

/-- Quantitative, volume-independent recovery. No positivity assumption
or estimate of the norm of the Hamiltonian is needed for this version. -/
theorem quantify {Ω : Set (Site L)} {P : Operator (Site L)} {b r d τ : ℝ}
    (hu : 0 < u) (h : Cost (generators (squareBox he) t u e) Ω P N k b)
    (hr : 0 < r) (hk : 3*N*r*rate t u ≤ 1/2) (hc : 4*|u| * r ≤ 1/2)
    (ht : 0 < τ) (hd : τ < d) (hn : (n:ℝ)*d < r) :
    ∃ (F : Test (Site L) (2*N*n)) (Q : Operator (Site L)), F.Local Ω ∧
      F.variation ≤ 2^n/τ^(N+k)*(b*(4/u)^N) ∧
      F.output (squareBox he) t u e τ =
        frame (-generator (squareBox he) t u e) (N*n*τ) Q ∧
      ‖P-Q‖ ≤ b*(4/u)^N * 2^(2*N) / r^(N+k) * (2*τ/d)^n := by
  obtain ⟨F,g,hF,hs,hv,hg,hf⟩ := raw (squareBox he) t u e hu h
  have ha := expand_raw (squareBox he) t u e hf
  have hw := disk he t u e hs hk hc
  have hy := Mesh.recover hr (frame_lim hg _ _) (N+k) hw ha ht hd hn
  refine ⟨F.estimate (N+k) n τ,_,hF.estimate _ _ _,?_,
    out_estimate (squareBox he) t u e ha n ht,hy.trans ?_⟩
  · exact (var_estimate _ _ _ ht).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have hd0 := ht.trans hd
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hv (by positivity)) (by positivity)) (by positivity)

theorem quantify_ground {Ω : Set (Site L)} {P : Operator (Site L)} {b r d τ : ℝ}
    (hu : 0 < u) (h : Cost (generators (squareBox he) t u e) Ω P N k b)
    (hr : 0 < r) (hk : 3*N*r*rate t u ≤ 1/2) (hc : 4*|u| * r ≤ 1/2)
    (ht : 0 < τ) (hd : τ < d) (hn : (n:ℝ)*d < r)
    (hp : (generator (squareBox he) t u e).PosSemidef) :
    ∃ F : Test (Site L) (2*N*n), F.Local Ω ∧
      F.variation ≤ 2^n/τ^(N+k)*(b*(4/u)^N) ∧
      ‖frame (-generator (squareBox he) t u e) (N*n*τ) P -
        F.output (squareBox he) t u e τ‖ ≤ b*(4/u)^N * 2^(2*N) / r^(N+k) * (2*τ/d)^n := by
  obtain ⟨F,Q,hF,hv,heq,hq⟩ := quantify t u e he hu h hr hk hc ht hd hn
  refine ⟨F,hF,hv,?_⟩
  rw [heq]
  exact (frame_le hp (by positivity) _ _).trans hq


/-- Recover the spin transfer current on a walk. The error and the
variation are independent of the system size, energy shift and ordering
of the unused modes. -/
theorem current {Ω : Set (Site L)} {i j : Site L} {a : ℕ} {r d τ : ℝ}
    (ht : 0 < t) (hu : 0 < u) (walk : Walk (squareBox he) Ω i j a)
    (hr : 0 < r) (hk : 3*((4*a+1:ℕ):ℝ)*r*rate t u ≤ 1/2)
    (hc : 4*|u| * r ≤ 1/2)
    (hτ : 0 < τ) (hd : τ < d) (hn : (n:ℝ)*d < r) :
    ∃ (F : Test (Site L) (2*(4*a+1)*n)) (Q : Operator (Site L)), F.Local Ω ∧
      F.variation ≤ 2^n/τ^(4*a+1+2*a)*((4/t)^(2*a)*(4/u)^(4*a+1)) ∧
      F.output (squareBox he) t u e τ =
        frame (-generator (squareBox he) t u e) (((4*a+1:ℕ):ℝ)*n*τ) Q ∧
      ‖act (shiba (squareBox he) (spinOrder _))ᴴ (twist (spinOrder _) i j)-Q‖ ≤
        (4/t)^(2*a)*(4/u)^(4*a+1) * 2^(2*(4*a+1)) / r^(4*a+1+2*a) * (2*τ/d)^n :=
  quantify t u e he hu (generate_ring (squareBox he) t u e ht walk)
    hr hk hc hτ hd hn

end Test
end Record
end Hubbard.Electron
