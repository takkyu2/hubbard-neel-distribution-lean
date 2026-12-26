module

public import Hubbard.Joint
public import Hubbard.Auxiliary
public import Hubbard.Compact

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

namespace Box
variable {L : ℕ} {X : Type} [Fintype X]

def mean (ψ : Ket (Site L)) : State :=
  ∑ x : Site L, (XY.volume L)⁻¹ •
    (fun w => Axis.Moments (up _) ψ (relabel (shiftMap L x) w))

theorem mean_apply (ψ : Ket (Site L)) (w : Word Cell) :
    mean ψ w = (XY.volume L : ℂ)⁻¹ * ∑ x, Axis.Moments (up _) ψ (relabel (shiftMap L x) w) := by
  simp [mean,Finset.sum_apply,Complex.real_smul,Finset.mul_sum]

theorem invariant (ψ : Ket (Site L)) : Invariant (mean ψ) := by
  intro y w
  simp only [mean_apply]
  apply congrArg ((XY.volume L:ℂ)⁻¹ * ·)
  have he (x : Site L) : shiftMap L x ∘ (y + ·) = shiftMap L (x + project L y) := by
    funext z
    simp [shiftMap,add_assoc]
  simp_rw [relabel_comp,he]
  simpa only [Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight (project L y))
    (fun x => Axis.Moments (up _) ψ (relabel (shiftMap L x) w))

theorem bound {ψ : Ket (Site L)} (h : mass ψ = 1) : mean ψ ∈ bounded := by
  have hc : Convex ℝ bounded := convex_pi (fun _ _ => convex_closedBall _ _)
  exact hc.sum_mem (fun _ _ => (inv_nonneg.mpr (volume_pos L).le)) (sum_weight L)
    (fun _ _ => mem_bounded.mpr fun _ => (moment_bound _ ψ).trans_eq h)

def index (x : Site L) (i : Cell) : Mode (Site L) := up _ (shiftMap L x i)

omit [Fintype X] in
theorem inj (x : Site L) (f : X ↪ Cell) (hf : Function.Injective (project L ∘ f)) :
    Function.Injective (index x ∘ f) := by
  intro i j he
  exact hf (add_left_cancel ((up (Site L)).injective he))

def select (x : Site L) (f : X ↪ Cell) (hf : Function.Injective (project L ∘ f)) :
    X ↪ Mode (Site L) := ⟨index x ∘ f,inj x f hf⟩

omit [Fintype X] in
theorem restrict {ψ : Ket (Site L)} (f : X ↪ Cell) (hf : Function.Injective (project L ∘ f)) :
    pull f (mean ψ) =
      ∑ x : Site L, (XY.volume L)⁻¹ • pull (select x f hf) (pureMoments ψ) := by
  funext w
  simp only [pull,mean,Finset.sum_apply,Pi.smul_apply,Axis.Moments,relabel_comp]
  rfl

theorem local_valid {ψ : Ket (Site L)} (hn : mass ψ = 1)
    (f : X ↪ Cell) (hf : Function.Injective (project L ∘ f)) :
    pull f (mean ψ) ∈ ensembles X := by
  rw [restrict f hf]
  exact convex_closedConvexHull.sum_mem (fun _ _ => inv_nonneg.mpr (volume_pos L).le) (sum_weight L)
    (fun x _ => pure_restrict (select x f hf) ψ hn)

theorem limit {l : ℕ → ℕ} {ψ : ∀ n, Ket (Site (l n))} {ω : State}
    (hl : Tendsto l atTop atTop) (hn : ∀ n, mass (ψ n) = 1)
    (ht : Tendsto (fun n => mean (ψ n)) atTop (𝓝 ω)) : TI ω := by
  refine ⟨limit_local ht ?_,limit_invariant ht (Eventually.of_forall fun n => invariant _)⟩
  intro Y inst f
  exact (hl.eventually (project_eventually_injective f)).mono fun n h => local_valid (hn n) _ h

end Box
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

namespace Box
variable {L : ℕ} {X : Type} [Fintype X]

theorem spin_mean {ι : Type} [Fintype ι] (a b : ℝ) (w : Word Cell)
    (m : ι → State) (c : ℂ) :
    XY.spin a b (fun v => c * ∑ i, m i v) w = c * ∑ i, XY.spin a b (m i) w := by
  induction w generalizing m with
  | nil => simp [XY.spin]
  | cons z w ih =>
    obtain ⟨x,s⟩ := z
    have hp (p : Word Cell) :
        prependWord p (fun v => c * ∑ i, m i v) = fun v => c * ∑ i, prependWord p (m i) v := rfl
    rw [XY.spin,hp,hp,hp,ih,ih,ih,ih]
    simp only [XY.spin,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring

theorem iso {ψ : Ket (Site L)} (h : Axis.singlet (up _) ψ) : Isotropic (mean ψ) := by
  let m (x : Site L) : State := fun w => Axis.Moments (up _) ψ (relabel (shiftMap L x) w)
  have he : mean ψ = fun w => (XY.volume L:ℂ)⁻¹ * ∑ x, m x w := funext (mean_apply ψ)
  rw [he]
  constructor
  · intro z hz
    funext w
    have hh (x : Site L) : phase z (m x) w = m x w := by
      have h' := congrFun (h.phase _ hz) (relabel (shiftMap L x) w)
      simpa only [rotate,phase_relabel,Function.comp_def] using! h'
    simp only [phase,rotate] at hh ⊢
    rw [mul_left_comm,Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => hh i)
  intro a b hab
  funext w
  rw [spin_mean]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  exact (spin_relabel a b _ (shiftMap L i) w).symm.trans (congrFun (h.spin _ hab) _)

theorem iso_limit {u : ℕ → State} {ω : State}
    (ht : Tendsto u atTop (𝓝 ω)) (hh : ∀ n, Isotropic (u n)) : Isotropic ω := by
  constructor
  · intro z hz
    funext w
    apply tendsto_nhds_unique _ (tendsto_pi_nhds.mp ht w)
    have hf : Continuous (fun η => phase z η w) := continuous_const.mul (continuous_apply w)
    exact (hf.continuousAt.tendsto.comp ht).congr (fun n => congrFun ((hh n).azimuth z hz) w)
  intro a b hab
  funext w
  apply tendsto_nhds_unique _ (tendsto_pi_nhds.mp ht w)
  exact ((cont_spin a b w).continuousAt.tendsto.comp ht).congr (fun n => congrFun ((hh n).meridian a b hab) w)

end Box
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

namespace Box
variable {L : ℕ} {X : Type} [Fintype X]

open XY.Square
open XY.Square.Diag

theorem diag {ψ : Ket (Site L)} (hn : mass ψ = 1) (F : Finset Cell)
    (hf : Function.Injective (project L ∘ inPatch F)) (g : Config F → ℝ) :
    ZWindow.read (mean ψ) F g = Window.avg fun x : Site L =>
      (born ψ hn).E (fun σ => g (σ ∘ select x (inPatch F) hf)) := by
  have he (x : Site L) : Diag.mean (pull (select x (inPatch F) hf) (pureMoments ψ)) g =
      (born ψ hn).E (fun σ => g (σ ∘ select x (inPatch F) hf)) := by
    rw [mean_pull (ensemble_family (pure_ensemble hn))]
    simp only [Diag.mean,prob_pure]
    rfl
  simp only [ZWindow.read,restrict _ hf,Window.avg_eq,← he,Diag.mean,Diag.prob,Diag.entry,Finset.sum_apply,
    Pi.smul_apply,Complex.re_sum,Complex.smul_re,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc,← Finset.mul_sum,div_eq_inv_mul,XY.volume]

end Box

namespace Electron

variable {X : Type} [Fintype X] {G : Lattice X} {o : Ordering X} {U : Operator X}

theorem Decode.comm (h : Decode G o U) (i : X) : Commute (n o i true) U := by
  have he : act U (n o i true) = n o i true := by
    conv_lhs => rw [n_eq]
    exact h.count i
  change n o i true * U = U * n o i true
  conv_rhs => rw [← he,act,← mul_assoc,← mul_assoc,h.unit.rev,one_mul]

theorem Decode.support (h : Decode G o U) {σ τ} (hh : U σ τ ≠ 0) : σ ∘ up X = τ ∘ up X := by
  funext i
  have he := congrFun (congrArg (fun A : Operator X => A *ᵥ Pi.single τ 1) (h.comm i).eq) σ
  simp only [n_eq,← Matrix.mulVec_mulVec,number_action] at he
  have ha : hop (i,true) (i,true) *ᵥ Pi.single τ (1:ℂ) =
      if τ (i,true) then Pi.single τ 1 else 0 := by
    funext γ
    by_cases hg : γ = τ
    · subst γ; cases hτ : τ (i,true) <;> simp [number_action,hτ]
    cases hτ : τ (i,true) <;> simp [number_action,Pi.single_eq_of_ne hg]
  rw [ha] at he
  change σ (i,true) = τ (i,true)
  cases hσ : σ (i,true) <;> cases hτ : τ (i,true) <;> simp_all [Matrix.mulVec_single]

theorem Decode.read (h : Decode G o U) (g : Config X → ℝ) :
    act U (Electron.read (fun σ => g (σ ∘ up X))) = Electron.read (fun σ => g (σ ∘ up X)) := by
  let A : Operator X := Electron.read (fun σ => g (σ ∘ up X))
  have he : A * U = U * A := by
    ext σ τ : 1
    unfold A
    rw [Electron.read,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases hh : U σ τ = 0
    · simp [hh]
    rw [h.support hh,mul_comm]
  change act U A = A
  rw [act,mul_assoc,he,← mul_assoc,show Uᴴ * U = 1 from h.unit,one_mul]

theorem Decode.expect (h : Decode G o U) (ψ : Ket X) (hn : mass ψ = 1)
    (g : Config X → ℝ) : (born (U *ᵥ ψ) ((act_norm h.unit ψ).trans hn)).E (fun σ => g (σ ∘ up X)) =
      (born ψ hn).E (fun σ => g (σ ∘ up X)) := by
  apply Complex.ofReal_injective
  rw [← read_ev,← read_ev,ev_post]
  exact congrArg (ev ψ) (h.read g)

end Electron
end Hubbard
