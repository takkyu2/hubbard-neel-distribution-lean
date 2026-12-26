module

public import Hubbard.FanPrices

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

variable {a : Bond L} {x₀ y₀ : Site L}



omit [CompleteSpace E] in
theorem Spend.right_map (h : Spend ω Λ Ω d V b)
    (W : Operator (Site L) →L[ℝ] E) (A : Operator (Site L)) (hR : 0 ≤ R)
    (hh : ∀ k ≤ d, ∀ B, Circuit ω Λ Ω k B → ‖W (B * A)‖ ≤ R) :
    ‖W (V * A)‖ ≤ b * R :=
  h.norm_map (W.comp ((ContinuousLinearMap.mul ℝ _).flip A)).toLinearMap hR hh

omit [CompleteSpace E] in
theorem Spend.left_map (h : Spend ω Λ Ω d V b)
    (W : Operator (Site L) →L[ℝ] E) (A : Operator (Site L)) (hR : 0 ≤ R)
    (hh : ∀ k ≤ d, ∀ B, Circuit ω Λ Ω k B → ‖W (A * B)‖ ≤ R) :
    ‖W (A * V)‖ ≤ b * R :=
  h.norm_map (W.comp (ContinuousLinearMap.mul ℝ _ A)).toLinearMap hR hh



theorem Clears.shifted
    (h : Clears he ω (Halo.grow Y n) T r δ q W)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hT : Real.exp (-T) ≤ burst r J q)
    (hp : p ∈ Halo.grow Y n) (hV : Circuit ω Λ (Halo.grow Y n) d V)
    (hs : Priced he ω Y n d 1 q J R W) :
    ‖W (V * (bad p - r • outgoing he ω p))‖ ≤ δ + 2 * burst r J q ^ 2 * R := by
  have he' : bad p - r • outgoing he ω p =
      firstResidual he ω p T r - Real.exp (-T) • r • outgoing he ω p := by
    rw [firstResidual,sub_smul,one_smul];abel
  rw [he',mul_sub,Matrix.mul_smul,Matrix.mul_smul,map_sub,map_smul,map_smul]
  have hJ := zero_le_one.trans hw.scale
  have hu := (hV.mono (Halo.grow_mono Y (Nat.le_succ n))).spend.mul (outgoing_price hp)
  have hh := hs.test hJ hR le_rfl (show 1 < q from hw.size) hu
  rw [one_mul,pow_one] at hh
  have hg := h.first_order hw hR hp hV (hs.later (by decide))
  refine (norm_sub_le ..).trans ((add_le_add hg (show ‖Real.exp (-T) • r • W (V * outgoing he ω p)‖ ≤ burst r J q ^ 2 * R from ?_)).trans_eq
    (by ring))
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
    (Real.exp_pos _).le).trans (burst_tail hw hR hT)



theorem Clears.off_diagonal
    (h : Clears he ω (Halo.grow Y (n+1)) T r δ q W)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hx : a.1 ∈ Halo.grow Y n)
    (hy : tip Λ a ∈ Halo.grow Y n)
    (hV : Circuit ω Λ (Halo.grow Y n) d V)
    (hs : Priced he ω Y n d 2 (q+q) J R W) :
    |r| * ‖W (V * offPair he ω a * bad (tip Λ a))‖ ≤ δ + burst r J q ^ 2 * R := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (burst_gain hw hR)
  have hJ := zero_le_one.trans hw.scale
  have hN := mul_nonneg hJ hR
  have hω := Halo.grow_mono Y (Nat.le_succ n)
  have hu := (hV.mono hω).spend.mul (off_price hx)
  rw [one_mul] at hu
  refine hu.right_map W _ (add_nonneg hw.error (mul_nonneg (burst_nonneg ..) hN)) ?_
  intro k hk B hB
  refine h.defect hw hN (hω hy) hB ?_
  have := hw.size
  simpa only [pow_one] using hs.shift (l:=1) (q':=q) (v:=1) hk (by omega) (by omega)

theorem Clears.pair_drop
    (h : Clears he ω (Halo.grow Y (n+1)) T r δ q W)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hT : Real.exp (-T) ≤ burst r J q)
    (hx : a.1 ∈ Halo.grow Y n) (hy : tip Λ a ∈ Halo.grow Y n)
    (hV : Circuit ω Λ (Halo.grow Y n) d V)
    (hs : Priced he ω Y n d 1 (q+q) J R W) :
    ‖W (V * pairR ω r a.1 (tip Λ a))‖ ≤ 2*δ + 3 * burst r J q ^ 2 * R := by
  have hh := (h.mono (Halo.grow_mono Y (Nat.le_succ n))).shifted hw hR hT hx
    (hV.mul (Circuit.mask (.defect hy))) (hs.narrow le_rfl le_rfl (by omega))
  have hg := h.off_diagonal hw hR hx hy hV (hs.later (by decide))
  rw [pair_expansion he,mul_add,Matrix.mul_smul,← mul_assoc,← mul_assoc V (offPair he ω a),
    map_add,map_smul]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (add_le_add hh hg).trans_eq (by ring)


end Charge
end Hubbard.Electron
