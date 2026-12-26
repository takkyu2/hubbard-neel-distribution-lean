module

public import Hubbard.Timing
public import Hubbard.Sampling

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

namespace Signal
open Pieces Script Motion Sampling
namespace TimedInput
variable {D : Type} {t u e T τ : ℝ} {n m : ℕ} {v : Input X D}
    {a : Field X}

structure Kit (m n : ℕ) (τ : ℝ) where
  h : Span
  hp : 0 < τ
  hn : 0 < n
  fits : m*h.val/2 ≤ τ

namespace Kit
variable (K : Kit m n τ)

def lead (K : Kit m n τ) : Span :=
  ⟨4*τ-m*K.h.val/2,by linarith only [K.hp,K.fits]⟩

def waitFor (K : Kit m n τ) : Span :=
  ⟨τ-m*K.h.val/2,by linarith only [K.fits]⟩

def tick (K : Kit m n τ) : Span := ⟨τ/n,div_nonneg K.hp.le (Nat.cast_nonneg _)⟩

def script := fixed K.lead none ++ shots m n K.h ++ fixed K.waitFor none ++ grid m n K.tick

theorem step : (n:ℝ)*K.tick.val = τ := by
  have h : (0:ℝ) < n := by exact_mod_cast K.hn
  change (n:ℝ)*(τ/n) = τ
  field_simp

theorem time : duration K.script = 8*τ := by
  rw [script,duration_add,duration_add,duration_add,duration_shots,grid,duration_block,
    Nat.cast_mul,mul_assoc,K.step]
  simp only [fixed,duration,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,lead,waitFor,
    Nat.cast_ofNat]
  ring

variable (s : Schedule X m) (j : Fin (n+1)) (a : Field X)

theorem expense_eq :
    expense t u T K.script (send s j a) =
      (∑ i, bill t u T (fun p => (s i p:ℂ))) * K.h.val +
        bill t u T a * Sampling.sample n τ j.val := by
  rw [script,expense_add,expense_add,expense_add,expense_grid,expense_shots]
  simp [fixed,expense,send,bill_one,tick,Sampling.sample]

theorem view_eq (G : Lattice X) :
    let A := -generator G t u e
    let z := Sampling.sample n τ j.val
    view G t u e K.script (send s j a) =
      Flow.U A K.lead.val * action G t u e s K.h.val *
        Flow.U A (z-m*K.h.val/2) * Flow.U (tilt G t u e a) z *
        Flow.U A (4*τ-2*z) := by
  have h1 : (τ-m*K.h.val/2) + j.val*K.tick.val = Sampling.sample n τ j.val-m*K.h.val/2 := by
    have he : Sampling.sample n τ j.val = n*K.tick.val + j.val*K.tick.val := by
      simp [Sampling.sample,tick,add_mul]
    rw [he,K.step]; ring
  have h2 : 2*((n:ℝ)-j.val)*K.tick.val = 4*τ-2*Sampling.sample n τ j.val := by
    have he : Sampling.sample n τ j.val = n*K.tick.val+j.val*K.tick.val := by
      simp [Sampling.sample,tick,add_mul]
    rw [he]
    linarith only [K.step]
  rw [script,view_add,view_add,view_add,view_grid,view_shots,h2]
  simp only [fixed,view,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,send,tilt_one,waitFor]
  rw [← mul_assoc,← mul_assoc,mul_assoc _ (Flow.U _ (τ-_)),← Record.U_add,h1]
  rfl



theorem simple_charge {Y : Finset X} {f : Field X}
    (hf : ∀ p, ‖f p‖ = 1) (hl : ∀ p, p.1 ∉ Y → f p = 1)
    (hT : T*speed t u 1 ≤ 1/2) :
    bill t u T f ≤ 16*|u| * Y.card := by
  have h1 : weight (change u f) ≤ 2*|u| * Y.card := by
    have he : weight (change u f) = ∑ p ∈ Y ×ˢ (Finset.univ : Finset Bool), ‖change u f p‖ := by
      refine (Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => ?_)).symm
      simp only [Finset.mem_product,Finset.mem_univ,and_true] at hp
      simp [change,hl p hp]
    rw [he]
    refine (Finset.sum_le_card_nsmul _ _ |u| (fun p _ => ?_)).trans ?_
    · rw [change,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
      have hx := norm_sub_le (f p) 1
      rw [hf,norm_one] at hx
      nlinarith [mul_le_mul_of_nonneg_left hx (abs_nonneg u)]
    · simp [nsmul_eq_mul]
      ring_nf
      exact le_rfl
  have h2 : weight (change u f - imag (change u f)) ≤ weight (change u f) := by
    rw [weight_imag_eq]
    exact Finset.sum_le_sum fun p _ => Complex.abs_re_le_norm _
  rw [bill,fee]
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hT (weight_nonneg (change u f))]

theorem expense_le {Y : Finset X}
    (hs : ∀ i p, |s i p| = 1 ∧ (p.1 ∉ Y → s i p = 1))
    (hT : T*speed t u 1 ≤ 1/2) :
    expense t u T K.script (send s j a) ≤
      16*|u| * Y.card * (m*K.h.val) + bill t u T a * Sampling.sample n τ j.val := by
  rw [expense_eq]
  apply add_le_add_left
  rw [← mul_assoc,mul_comm _ (m:ℝ)]
  apply mul_le_mul_of_nonneg_right _ K.h.2
  have hh (i : Fin m) : bill t u T (fun p => (s i p:ℂ)) ≤ 16*|u| * Y.card :=
    simple_charge (fun p => by simpa using (hs i p).1)
      (fun p hp => by simp [(hs i p).2 hp]) hT
  simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)



end Kit
end TimedInput
end Signal
end Record
end Hubbard.Electron


noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Signal
open Pieces Script Motion Sampling
namespace TimedInput
variable {D : Type} {t u e T τ ε η : ℝ} {n m : ℕ} {v : Input X D}
    {a : Field X}
namespace Kit
variable (K : Kit m n τ)



theorem merge (A B Q : Operator X) (z k l : ℝ) :
    Flow.U A (k-l) * Test.frame A l Q * Flow.U A (z-l) * Flow.U B z *
        Flow.U A (k-2*z) * U A (-((2*k:ℝ):ℂ)) =
      transport A k Q * transport A ((k:ℂ)+z) (Flow.U B z * U A (-(z:ℂ))) := by
  have h1 : Flow.U A (k-l) * Flow.U A l = Flow.U A k := by rw [← Record.U_add,sub_add_cancel]
  have h2 : Flow.U A l * Flow.U A (z-l) = Flow.U A z := by rw [← Record.U_add,add_sub_cancel]
  have h3 : U A (-(k:ℂ)) * U A ((k:ℂ)+z) = Flow.U A z := by
    rw [← Motion.U_add,neg_add_cancel_left,U_real]
  have h4 : Flow.U A (k-2*z) * U A (-((2*k:ℝ):ℂ)) =
      U A (-(z:ℂ)) * U A (-((k:ℂ)+z)) := by
    rw [← U_real,← Motion.U_add,← Motion.U_add]
    congr 1
    push_cast
    ring
  simp only [Test.frame,transport,← mul_assoc]
  rw [h1,mul_assoc (_ * Q) (Flow.U A l),h2,mul_assoc _ (Flow.U A (k-2*z)),h4,
    U_real A k,mul_assoc (_ * Q) (U A (-(k:ℂ))),h3]
  simp only [mul_assoc]



variable (F : Test X m) (G : Lattice X) (t u e : ℝ)

def after (A B : Operator X) (k z : ℝ) :=
  transport A ((k:ℂ)+z) (Flow.U B z * U A (-(z:ℂ)))

theorem read_pulse {Q : Operator X}
    (h : F.output G t u e K.h.val =
      Test.frame (-generator G t u e) (m*K.h.val/2) Q)
    (j : Fin (n+1)) (f : Field X) :
    let A := -generator G t u e
    (∑ i, (F.coeff i:ℂ) • view G t u e K.script (send (F.mask i) j f)) *
      U A (-(duration K.script:ℂ)) =
        transport A ((4*τ:ℝ):ℂ) Q *
          after A (tilt G t u e f) (4*τ) (Sampling.sample n τ j.val) := by
  let A := -generator G t u e
  let B := tilt G t u e f
  let z := Sampling.sample n τ j.val
  have ha : ∑ i, (F.coeff i:ℂ) • view G t u e K.script (send (F.mask i) j f) =
      Flow.U A K.lead.val * F.output G t u e K.h.val *
        Flow.U A (z-m*K.h.val/2) * Flow.U B z * Flow.U A (4*τ-2*z) := by
    simp only [K.view_eq,Test.output,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,z,A,B]
  rw [ha,h,K.time,show (8:ℝ)*τ = 2*(4*τ) by ring]
  exact merge A B Q z (4*τ) (m*K.h.val/2)

end Kit
end TimedInput
end Signal
end Record
end Hubbard.Electron
