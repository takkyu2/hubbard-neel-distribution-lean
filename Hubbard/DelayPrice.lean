module

public import Hubbard.TwoSlots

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

open Set
variable {N : ℕ} {u P : ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] E}
local notation "H₀" => K he ω r e
local notation "Hs" => spinGenerator he ω

variable {v t : ℝ} {f g : ℝ → E}

variable {U : Operator (Site L)} {l j₀ : ℕ}
  {F : ℝ → Operator (Site L) →L[ℝ] Operator (Site L) →L[ℝ] E}



theorem TwoSlots.separate
    (h : TwoSlots he ω Ω t T r e δ q W F)
    (hΩ : Halo.grow Y (n+(q+q)) ⊆ Ω)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (ht : 1 ≤ J^q * R)
    (ha : Affordable he Ω t r J δ R q)
    (hs : Priced he ω Y n d 0 q J R W)
    (hA : Circuit ω Λ (Halo.grow Y n) 0 U) (hU : Aligned U)
    (hB : Circuit ω Λ (Halo.grow Y n) d V) (hv : 0 ≤ t) :
    ‖F t U V - W (U * V)‖ ≤ swing he (Halo.grow Y n) r J (2*R) * t := by
  have hc := h.merge (d:=0) hΩ hw hR ht ha (by simpa only [Nat.zero_add] using hs) hB
  have hS := (Halo.grow_mono Y (Nat.le_add_right n (q+q))).trans hΩ
  have hd := (h.move _ _ (hB.mono hS)).evolve
  rw [← h.origin]
  refine aligned_motion (Z:=fun s => (F s).flip V) (e:=e)
    hv (zero_le_one.trans hw.scale) (by positivity) hA hU
    (fun s hst => hd s hst _ _ (hA.mono hS)) ?_
  intro s hst
  have hq := hw.size
  simpa only [pow_one] using hc s hst 1 (by decide) (by omega)



def delayCost (he : Even (L+3)) (Y : Finset (Site L)) (n : ℕ) (t r J R : ℝ) :=
  (((touch he (Halo.grow Y n)).card:ℝ) * 32) *
    (swing he (Halo.grow Y (n+1)) r J (2*(J*R)) * t)

theorem TwoSlots.delay
    (h : TwoSlots he ω (Halo.grow Y (n+4*q)) t T r e δ q W F)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (ht : 1 ≤ J^q * R)
    (ha : Affordable he (Halo.grow Y (n+4*q)) t r J δ R q)
    (hs : Priced he ω Y n (d+1) 1 (3*q) J R W)
    (hA : Circuit ω Λ (Halo.grow Y n) 0 U) (hU : Aligned U)
    (hB : Circuit ω Λ (Halo.grow Y n) d V) (hV : Aligned V) (hv : 0 ≤ t) :
    ‖F t U (bracket Hs V) - W (U * bracket Hs V)‖ ≤ delayCost he Y n t r J R := by
  have hh := spin_price hB hV
  have hJ := zero_le_one.trans hw.scale
  have hM := le_mul_of_one_le_left hR hw.scale
  have hq := hw.size
  have hs' : Priced he ω Y (n+1) (d+2) 0 q J (J*R) W := by
    simpa only [pow_one] using hs.shift (v:=0) (l:=1) (q':=q) (u:=d+2)
      (by omega) (by omega) (by omega)
  unfold delayCost
  refine hh.norm_map (F t U - W.comp (ContinuousLinearMap.mul ℝ _ U)).toLinearMap
    (by unfold swing;positivity) ?_
  intro k hk B hB'
  exact h.separate (Halo.grow_mono Y (show n+1+(q+q) ≤ n+4*q by omega)) hw
    (hR.trans hM) (ht.trans (mul_le_mul_of_nonneg_left hM (pow_nonneg hJ _)))
    (ha.mono (Finset.Subset.refl _) hM) (hs'.narrow hk le_rfl le_rfl)
    (hA.mono (Halo.grow_mono _ (Nat.le_succ _))) hU hB' hv


end Charge
end Hubbard.Electron
