module

public import Hubbard.PairPrices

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



theorem Clears.pair_map
    (h : Clears he ω (Halo.grow Y (n+1)) T r δ q W)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hT : Real.exp (-T) ≤ burst r J q)
    (hx : a.1 ∈ Halo.grow Y n) (hy : tip Λ a ∈ Halo.grow Y n)
    (hV : Spend ω Λ (Halo.grow Y n) d V b)
    (hs : Priced he ω Y n d 1 (q+q) J R W) :
    ‖W (V * pairR ω r a.1 (tip Λ a))‖ ≤ b * (2*δ + 3 * burst r J q ^ 2 * R) := by
  have hδ := hw.error
  refine hV.right_map W _ (by positivity) ?_
  intro k hk B hB
  exact h.pair_drop hw hR hT hx hy hB (hs.narrow hk le_rfl le_rfl)

theorem Clears.map_pair
    (h : Clears he ω (Halo.grow Y (n+1)) T r δ q (backwards W))
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hT : Real.exp (-T) ≤ burst r J q)
    (hx : a.1 ∈ Halo.grow Y n) (hy : tip Λ a ∈ Halo.grow Y n)
    (hV : Spend ω Λ (Halo.grow Y n) d V b)
    (hs : Priced he ω Y n d 1 (q+q) J R W) :
    ‖W ((pairR ω r a.1 (tip Λ a))ᴴ * V)‖ ≤ b * (2*δ + 3 * burst r J q ^ 2 * R) := by
  simpa only [backwards_apply,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    using h.pair_map hw hR hT hx hy hV.adjoint hs.adjoint

theorem Clears.failure_map
    (h : Clears he ω (Halo.grow Y n) T r δ q W)
    (hg : Clears he ω (Halo.grow Y (n+q)) T r δ q (backwards W))
    (hw : Window T r J δ q) (hR : 0 ≤ R)
    (hx : x₀ ∈ Halo.grow Y n) (hy : y₀ ∈ Halo.grow Y n)
    (hV : Spend ω Λ (Halo.grow Y n) d V b)
    (hs : Priced he ω Y n d 2 (q+q) J R W) :
    ‖W (failure x₀ y₀ * V * failure x₀ y₀)‖ ≤ b * (4 * (2*δ + burst r J q ^ 2 * R)) := by
  have hδ := hw.error
  refine hV.norm_map (W.comp (ContinuousLinearMap.mulLeftRight ℝ _ (failure x₀ y₀)
    (failure x₀ y₀))).toLinearMap (by positivity) ?_
  intro k hk B hB
  exact h.double_failure hg hw hR hx hy hB (hs.narrow hk le_rfl le_rfl)



/-- A bond forces one extra circuit hop, then the pair correction or the two
boundary defects require two more. -/
theorem Clears.bond
    (h : Clears he ω (Halo.grow Y (n+1+q)) T r δ q W)
    (hg : Clears he ω (Halo.grow Y (n+1+q)) T r δ q (backwards W))
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hT : Real.exp (-T) ≤ burst r J q)
    (hV : Circuit ω Λ (Halo.grow Y n) d V) (hA : Aligned V)
    (hs : Priced he ω Y n d 2 (1+q+q) J R W)
    (ha : a ∈ touch he (Halo.grow Y n)) :
    ‖W (edgeDelta he ω r V a)‖ ≤ 96*δ + 80 * burst r J q ^ 2 * (J * R) := by
  have hq := hw.size
  have h₁ := Halo.grow_mono Y (show n+1+1 ≤ n+1+q by omega)
  have h₂ := Halo.grow_mono Y (show n+1 ≤ n+1+q by omega)
  obtain ⟨hx,hy⟩ := endpoints (Finset.Subset.refl _) ha
  have hm := make_price (o:=ω) hx hy (multiplicity_pos Λ a.1 a.2)
  have hv := (hV.mono (Halo.grow_mono Y (Nat.le_succ n))).spend
  have hs' : Priced he ω Y (n+1) (1+d) 1 (q+q) J (J*R) W := by
    simpa only [pow_one] using hs.shift (l:=1) (q':=q+q) (v:=1)
      (show 1+d ≤ d+1 by omega) (by omega) (by omega)
  have hR' := mul_nonneg (zero_le_one.trans hw.scale) hR
  have hl := (hg.mono h₁).map_pair hw hR' hT hx hy (hm.comm hv) hs'
  have hr := (h.mono h₁).pair_map hw hR' hT hx hy (hm.adjoint.comm hv) hs'
  have hh := (step_price (o:=ω) hx hy (multiplicity_pos Λ a.1 a.2)).comm hv
  have hf := (h.mono h₂).failure_map hg hw hR' hx hy hh (hs'.later (by decide))
  rw [edgeDelta,bond_reduction ω hA (show a.1 ≠ tip Λ a from (squareBox he).ne _ _) r,map_add,map_add]
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add hl hr)) hf).trans_eq
    (by ring))



def chargeError (he : Even (L+3)) (Ω : Finset (Site L)) (r J δ R : ℝ) (q : ℕ) :=
  |r| * (((touch he Ω).card:ℝ) * (96*δ + 80 * burst r J q ^ 2 * (J * R)))

theorem Clears.local_spin (e : ℝ)
    (h : Clears he ω (Halo.grow Y (n+1+q)) T r δ q W)
    (hg : Clears he ω (Halo.grow Y (n+1+q)) T r δ q (backwards W))
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hT : Real.exp (-T) ≤ burst r J q)
    (hV : Circuit ω Λ (Halo.grow Y n) d V) (hA : Aligned V)
    (hs : Priced he ω Y n d 2 (1+q+q) J R W) :
    ‖W (bracket (K he ω r e) V) - (r^2) • W (bracket (spinGenerator he ω) V)‖ ≤
      chargeError he (Halo.grow Y n) r J δ R q := by
  have hh : bracket (spinGenerator he ω) V = -bracket (Exchange.sum Λ (unperturbed ω)) V :=
    by rw [spinGenerator,bracket,bracket,neg_mul,mul_neg];abel
  rw [hh,map_neg,smul_neg,sub_neg_eq_add,← map_smul,← map_add,
    (near_support he hV.boundary.2.2).eq hA,map_smul,map_sum,norm_smul,Real.norm_eq_abs,abs_neg,
    chargeError]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans ?_) (abs_nonneg _)
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun a ha => h.bond hg hw hR hT hV hA hs ha


end Charge
end Hubbard.Electron
