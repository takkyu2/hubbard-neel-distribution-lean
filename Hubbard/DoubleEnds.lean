module

public import Hubbard.ClearEnds

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
open Mask
variable {o} {G : Lattice X} {d m n : ℕ}

variable {b b' c : ℝ}

open ChargeFlow Support
variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {Y Ω : Finset (Site L)} {V : Operator (Site L)} {p : Site L}
local notation "Λ" => squareBox he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {W : Operator (Site L) →L[ℝ] E} {T r e R J : ℝ} {q : ℕ}

variable {δ : ℝ}



variable {u v l : ℕ} {U : Operator (Site L)}

omit [CompleteSpace E] in
theorem Priced.shift (h : Priced he ω Y n d m q J R W) (hd : u ≤ d+l)
    (hm : m ≤ l+v) {q' : ℕ} (hq : l+q' ≤ q) :
    Priced he ω Y (n+l) u v q' J (J^l * R) W := by
  intro z hz hz' k hk B hB
  rw [Nat.add_assoc] at hB
  rw [← mul_assoc,← pow_add,Nat.add_comm z l]
  exact h _ (by omega) (by omega) k (by omega) _ hB

omit [CompleteSpace E] in
theorem Priced.narrow (h : Priced he ω Y n d m q J R W)
    (hd : u ≤ d) (hm : m ≤ v) (hq : l ≤ q) :
    Priced he ω Y n u v l J R W :=
  fun _ ha hb _ hk => h _ (hm.trans ha) (hb.trans_le hq) _ (hk.trans (Nat.add_le_add_right hd _))

omit [CompleteSpace E] in
theorem Clears.prepend (h : Clears he ω Ω T r δ q W)
    (hv : Circuit ω Λ Ω d V) :
    Clears he ω Ω T r δ q (W.comp (ContinuousLinearMap.mul ℝ _ V)) := by
  intro p hp k B hB
  have hh := h p hp _ _ (hv.mul hB)
  rw [mul_assoc] at hh
  exact hh

theorem Clears.left_defect (h : Clears he ω (Halo.grow Y n) T r δ q (backwards W))
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hp : p ∈ Halo.grow Y n)
    (hV : Circuit ω Λ (Halo.grow Y n) d V)
    (hs : Priced he ω Y n d 1 q J R W) :
    ‖W (bad p * V)‖ ≤ δ + burst r J q * R := by
  simpa only [backwards_apply,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,bad_adj]
    using h.defect hw hR hp hV.adjoint hs.adjoint



variable {x₀ y₀ : Site L}

theorem Clears.left_prices
    (h : Clears he ω (Halo.grow Y (n+q)) T r δ q (backwards W))
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hp : p ∈ Halo.grow Y n)
    (hs : Priced he ω Y n d 2 (q+q) J R W) :
    Priced he ω Y n d 1 q J (δ + burst r J q * R)
      (W.comp (ContinuousLinearMap.mul ℝ _ (bad p))) := by
  intro l hl hu k hk B hB
  have hc := h.mono (Halo.grow_mono Y (show n+l ≤ n+q by omega))
  have hJ := zero_le_one.trans hw.scale
  have ht := hc.left_defect hw (show 0 ≤ J^l * R by positivity)
    (Halo.grow_mono Y (Nat.le_add_right n l) hp) hB
    (hs.shift hk (by omega) (by omega))
  refine ht.trans ?_
  rw [mul_add,mul_left_comm (J^l) (burst r J q)]
  exact add_le_add_left (le_mul_of_one_le_left hw.error (one_le_pow₀ hw.scale)) _

theorem Clears.double_defect
    (h : Clears he ω (Halo.grow Y n) T r δ q W)
    (hg : Clears he ω (Halo.grow Y (n+q)) T r δ q (backwards W))
    (hw : Window T r J δ q) (hR : 0 ≤ R)
    (hx : x₀ ∈ Halo.grow Y n) (hy : y₀ ∈ Halo.grow Y n)
    (hV : Circuit ω Λ (Halo.grow Y n) d V)
    (hs : Priced he ω Y n d 2 (q+q) J R W) :
    ‖W (bad x₀ * V * bad y₀)‖ ≤ 2*δ + burst r J q ^ 2 * R := by
  have hb := (h.prepend (Circuit.mask (.defect hx))).defect hw
    (add_nonneg hw.error (mul_nonneg (burst_nonneg ..) hR)) hy hV
    (hg.left_prices hw hR hx hs)
  rw [mul_assoc]
  refine hb.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hw.burst_le hw.error]



theorem Clears.double_failure
    (h : Clears he ω (Halo.grow Y n) T r δ q W)
    (hg : Clears he ω (Halo.grow Y (n+q)) T r δ q (backwards W))
    (hw : Window T r J δ q) (hR : 0 ≤ R)
    (hx : x₀ ∈ Halo.grow Y n) (hy : y₀ ∈ Halo.grow Y n)
    (hV : Circuit ω Λ (Halo.grow Y n) d V)
    (hs : Priced he ω Y n d 2 (q+q) J R W) :
    ‖W (failure x₀ y₀ * V * failure x₀ y₀)‖ ≤ 4 * (2*δ + burst r J q ^ 2 * R) := by
  have hG : Circuit ω Λ (Halo.grow Y n) 0 (good x₀) := .mask (.singly hx)
  have ht {p : Site L} {C : Operator (Site L)} (hp : p ∈ Halo.grow Y n)
      (hC : Circuit ω Λ (Halo.grow Y n) d C) :
      ‖W (bad p * C * failure x₀ y₀)‖ ≤ 2 * (2*δ + burst r J q ^ 2 * R) := by
    rw [missing,mul_add,← mul_assoc _ (good x₀),mul_assoc (bad p) C (good x₀),map_add,two_mul]
    exact (norm_add_le ..).trans (add_le_add
      (h.double_defect hg hw hR hp hx hC hs)
      (h.double_defect hg hw hR hp hy (hC.mul hG) hs))
  have he : failure x₀ y₀ = bad x₀ + bad y₀ * good x₀ := by
    rw [missing,good,((Commute.one_left _).sub_left (bad_comm x₀ y₀)).eq]
  rw [show failure x₀ y₀ * V = bad x₀ * V + bad y₀ * (good x₀ * V) by
    rw [he,add_mul,mul_assoc],add_mul,map_add]
  exact (norm_add_le ..).trans ((add_le_add (ht hx hV) (ht hy (hG.prefix hV rfl))).trans_eq (by ring))


end Charge
end Hubbard.Electron
