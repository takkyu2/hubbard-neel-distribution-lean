module

public import Hubbard.ElectronicStage

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


open Support
variable {i : X} {S : Finset X}
open ChargeFlow
variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {r e T P u : ℝ} {m N n l : ℕ} {B₀ : Operator (Site L)} {F : Finset (Site L)}
local notation "Λ" => squareBox he

open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : ℝ → Operator (Site L) →L[ℝ] E} {p : Site L} {f : ℝ → E}


open scoped ComplexOrder

omit [CompleteSpace E] in
theorem expose {V : Path L → Operator (Site L)}
    (hk : (K he ω r e).PosSemidef)
    (F : ℝ → Operator (Site L) →L[ℝ] E)
    (hf : ∀ t ∈ Icc 0 1, ∀ X, ‖F t X‖ ≤ ‖X‖)
    (heq : ∀ w, ∀ t ∈ Icc 0 1, F t (pass (K he ω r e) T T (nested ω Λ p w)) =
      W t (V w)) : Opens he W N T r p V := by
  let f := fun w t s => F t (pass (K he ω r e) T s (nested ω Λ p w))
  refine ⟨f,?_,heq⟩
  intro t ht
  refine ⟨?_,by simp,?_⟩
  · intro w _ s hs
    refine (hf _ ht _).trans ((pass_bound hk hs _).trans ?_)
    simpa only [tree,abs_of_pos (by norm_num : (0:ℝ)<24)] using nested_bound ω Λ p w
  intro w _ s _
  have hd := (F t).hasFDerivAt.comp_hasDerivAt s
    (pass_deriv (K he ω r e) (nested ω Λ p w) T s)
  rw [comm_evol he ω p r e 24] at hd
  simp only [Function.comp_def,Tree.coupling,map_add,map_smul,map_sum] at hd
  rw [add_zero]
  exact hd



theorem heat_chain (A : Operator X) (s t : ℝ) :
    heat A s * heat A t = heat A (s+t) := by
  let +nondep : NormedAlgebra ℚ (Op (Mode X)) := .restrictScalars ℚ ℝ _
  rw [heat,heat,heat,Flow.U,Flow.U,Flow.U,
    ← NormedSpace.exp_add_of_commute (((Commute.refl (-A)).smul_left s).smul_right t),
    ← add_smul]

theorem pass_right (A B : Operator X) (T : ℝ) :
    pass A T T B = B * heat A T := by
  simp [pass_apply,heat,Flow.U]

def drift (A : Operator X) (s t u z : ℝ) :=
  pass A (s+t+u) (t+u*z)

theorem drift_eq (A B : Operator X) (s t u z : ℝ) :
    drift A s t u z B = heat A (s+u-u*z) * B * heat A (t+u*z) := by
  rw [drift,pass_apply,show s+t+u-(t+u*z) = s+u-u*z by ring]
  rfl

theorem drift_deriv (A B : Operator X) (s t u z : ℝ) :
    HasDerivAt (fun v => drift A s t u v B)
      (drift A s t u z (u • bracket A B)) z := by
  have hh := (pass_deriv A B (s+t+u) (t+u*z)).scomp z
    (((hasDerivAt_id' z).const_mul u).const_add t)
  rw [map_smul]
  simpa only [mul_one,Function.comp_def,drift] using hh



variable {s t z : ℝ}

def panel (A B : Operator X) := ContinuousLinearMap.mulLeftRight ℝ (Operator X) A B

def backPanel (A B : Operator X) :=
  (panel A B).comp (starL' ℝ).toContinuousLinearMap

theorem panel_bound (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (C : Operator X) :
    ‖panel A B C‖ ≤ ‖C‖ :=
  (Bound.mul (Bound.mul hA (le_refl ‖C‖)) hB).trans_eq (by ring)

theorem backPanel_bound (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (C : Operator X) :
    ‖backPanel A B C‖ ≤ ‖C‖ :=
  (panel_bound hA hB Cᴴ).trans_eq (Matrix.l2_opNorm_conjTranspose C)

theorem drift_times (hs : T ≤ s) (ht : T ≤ t) (hu : 0 ≤ u) (hz : z ∈ Icc 0 1) :
    T ≤ s+u-u*z ∧ T ≤ t+u*z :=
  ⟨by nlinarith [hz.2],by nlinarith [hz.1]⟩



local notation "H₀" => K he ω r e
theorem drift_open (hk : (H₀).PosSemidef) (hT : 0 ≤ T)
    (hs : T ≤ s) (ht : T ≤ t) (hu : 0 ≤ u)
    (hB : ‖B₀‖ ≤ 1) (p : Site L) :
    Opens he (drift H₀ s t u) N T r p (rightWord ω Λ B₀ p) ∧
    Opens he (drift H₀ s t u) N T r p (leftWord ω Λ B₀ p) := by
  have hL := lower_norm ω p
  have hA := (Matrix.l2_opNorm_conjTranspose _).trans_le hL
  constructor
  · refine expose hk (fun z =>
      panel (heat H₀ (s+u-u*z) * B₀ * (lower ω p)ᴴ) (heat H₀ (t+u*z-T))) ?_ ?_
    · intro z hz
      obtain ⟨hl,hr⟩ := drift_times hs ht hu hz
      exact panel_bound ((Bound.mul
        (Bound.mul (contraction_time hk (hT.trans hl)) hB) hA).trans (by norm_num))
        (contraction_time hk (sub_nonneg.mpr hr))
    intro w z _
    rw [pass_right,drift_eq]
    change (_ * _ * _) * (_ * heat H₀ T) * heat H₀ (t+u*z-T) = _
    simp only [rightWord,mul_assoc,heat_chain,add_sub_cancel]
  refine expose hk (fun z =>
    backPanel (heat H₀ (s+u-u*z-T)) (lower ω p * B₀ * heat H₀ (t+u*z))) ?_ ?_
  · intro z hz
    obtain ⟨hl,hr⟩ := drift_times hs ht hu hz
    exact backPanel_bound (contraction_time hk (sub_nonneg.mpr hl))
      ((Bound.mul (Bound.mul hL hB)
        (contraction_time hk (hT.trans hr))).trans (by norm_num))
  intro w z _
  rw [pass_right,drift_eq]
  change heat H₀ (s+u-u*z-T) * (nested ω Λ p w * heat H₀ T)ᴴ * _ = _
  rw [Matrix.conjTranspose_mul,heat_adj hk,← mul_assoc (heat H₀ _) (heat H₀ T),heat_chain,sub_add_cancel]
  simp only [leftWord,mul_assoc]



theorem drift_stage (hk : (H₀).PosSemidef) (hT : 0 ≤ T)
    (hs : T ≤ s) (ht : T ≤ t) (hu : 0 ≤ u) :
    Stage he ω (drift H₀ s t u) m N T r e u := by
  constructor
  · intro l _ B hB z hz
    obtain ⟨hl,hr⟩ := drift_times hs ht hu hz
    have h : t+u*z ∈ Icc 0 (s+t+u) := ⟨hT.trans hr,by linarith⟩
    exact (pass_bound hk h B).trans hB.bound
  · exact fun _ _ _ _ _ _ _ => drift_deriv ..
  exact fun _ _ _ hB p _ _ => drift_open hk hT hs ht hu hB.bound p

/-- Both estimates apply on the full Fock space, in the operator norm,
at the canonical half-filled energy, independently of the mode ordering. -/
theorem ground_probes {ψ : Ket (Site L)} (h : Ground Λ ω r 1 ψ)
    (hb : Budget N T P r u) (hp : price 24 (N+1) ≤ P) (hm : 32*((m+2*N:ℕ):ℝ) ≤ P)
    (hs : T ≤ s) (ht : T ≤ t) (hn : 1 ≤ N)
    (hB : Test ω m B₀) (ha : Aligned B₀) (q : Probe N) :
    let A := K he ω r (energy Λ ω r 1 ψ)
    ‖q.read (fun z => drift A s t u z B₀)‖ ≤ 1/2^N ∧
    ‖q.read (fun z => drift A s t u z (u • bracket A B₀))‖ ≤ 1/2^N := by
  have H := drift_stage (m:=m) (N:=N) (at_bottom h) hb.buffer hs ht hb.slow
  exact ⟨H.decay hb hp hm hB q,H.rate hb hp hm hn hB ha q⟩


end Charge
end Hubbard.Electron
