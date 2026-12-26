module

public import Hubbard.GapMerge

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

open scoped ComplexOrder
variable {s₀ t₀ : ℝ}
  {Ψ : Operator (Site L) →L[ℝ] E}

variable {ξ : ℝ} {D : Operator (Site L)}

variable {M : ℕ}

variable {Gm : ℝ → Operator (Site L)}



theorem Level.suffix {k : ℤ} (hk : Level A k) (hb : Aligned B) : Level (A*B) k := by
  have hc : Commute (count X) B := Commute.sum_left _ _ _ fun i _ => hb i
  rw [Level,bracket,← mul_assoc, mul_assoc A B,← hc.eq,← mul_assoc A,← sub_mul]
  change bracket (count X) A * B = _
  rw [show bracket (count X) A = _ from hk,Matrix.smul_mul]

structure MaskPath (Ω : Finset (Site L)) (t : ℝ) (Gm : ℝ → Operator (Site L)) : Prop where
  origin : Gm 0 = 1
  mask : ∀ s ∈ Icc 0 t, Mask.Product Ω (Gm s)

theorem MaskPath.mono {D : Finset (Site L)} (h : MaskPath Ω t Gm) (hd : Ω ⊆ D) : MaskPath D t Gm :=
  ⟨h.origin,fun s hs => (h.mask s hs).mono hd⟩

theorem MaskPath.of_sub (h : MaskPath Ω t Gm) (hv : v ∈ Icc 0 t) {s : ℝ} (hs : s ∈ Icc 0 v) :
    Mask.Product Ω (Gm (v-s)) :=
  h.mask _ ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1).trans hv.2⟩



theorem masked_motion {k : ℤ} (hv : v ∈ Icc 0 t) (hJ : 0 ≤ J) (hR : 0 ≤ R)
    (hg : MaskPath (Halo.grow Y n) t Gm)
    (hV : Circuit ω Λ (Halo.grow Y n) d V) (hk : Level V k) (hs : k ≤ 0)
    (hd : ∀ s ∈ Icc 0 v, HasDerivAt (fun z => Z z (V * Gm (v-z)))
      (Z s (bracket H₀ (V * Gm (v-s)))) s)
    (hh : ∀ s ∈ Icc 0 v, ∀ l ≤ d+1, ∀ B,
      Circuit ω Λ (Halo.grow Y (n+1)) l B → ‖Z s B‖ ≤ J * R) :
    ‖Z v V - Real.exp ((k:ℝ)/2 * v) • Z 0 (V * Gm v)‖ ≤ swing he (Halo.grow Y n) r J R * v := by
  have hB (s) (h : s ∈ Icc 0 v) : Circuit ω Λ (Halo.grow Y n) d (V * Gm (v-s)) :=
    hV.mul (.mask (hg.of_sub hv h))
  have hx := cooling (α:=(k:ℝ)/2) (f:=fun z => Z z (V * Gm (v-z)))
    (g:=fun s => Z s (impulse he ω (Halo.grow Y n) r (V * Gm (v-s))))
    (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hs) (by norm_num)) hv.1
    (fun s h => by
      have hp := hd s h
      rw [ad_on_level he r e (hB s h).boundary.2.2 (hk.suffix (hg.of_sub hv h).aligned),
        map_sub,map_smul] at hp
      rwa [impulse,neg_smul,map_neg,← sub_eq_add_neg])
    (fun s h => impulse_bound r hJ hR (hB s h) (hh s h))
  rwa [sub_self,hg.origin,mul_one,sub_zero] at hx


variable [CompleteSpace E]

theorem masked_gap (hv : v ∈ Icc 0 t) (hw : Window T r J δ q) (hR : 0 ≤ R)
    (hG : MaskPath (Halo.grow Y n) t Gm)
    (hV : Circuit ω Λ (Halo.grow Y n) d V)
    (h : Clears he ω (Halo.grow Y n) T r δ q (backwards (Z v)))
    (hd : ∀ s ∈ Icc 0 v, HasDerivAt (fun z => Z z (clean (Halo.grow Y n) * V * Gm (v-z)))
      (Z s (bracket H₀ (clean (Halo.grow Y n) * V * Gm (v-s)))) s)
    (hs : ∀ s ∈ Icc 0 v, Priced he ω Y n d 1 q J R (Z s)) :
    ‖Z v V‖ ≤ ‖Z 0 (clean (Halo.grow Y n) * V * Gm v)‖ + mergeCost he (Halo.grow Y n) t r J δ R q := by
  have hJ := zero_le_one.trans hw.scale
  have hg := h.left_clean hw hR (hs v ⟨hv.1,le_rfl⟩) hV
  have hc := (Circuit.mask (.clean _)).prefix hV rfl
  obtain ⟨k,_,hk⟩ := hV.left_level
  have hh := masked_motion hv hJ hR hG hc hk (by omega) hd (fun s hst => by
    simpa only [pow_one] using hs s hst 1 le_rfl (show 1 < q from hw.size))
  have h₁ := (norm_le_norm_sub_add ..).trans (add_le_add_left hh _)
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at h₁
  have h₂ := (norm_le_norm_sub_add ..).trans (add_le_add hg h₁)
  have hdec : Real.exp ((↑(-(k:ℤ)):ℝ)/2 * v) ≤ 1 := by
    rw [Real.exp_le_one_iff,Int.cast_neg]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)) hv.1
  have ht := mul_le_mul_of_nonneg_left hv.2
    (show 0 ≤ swing he (Halo.grow Y n) r J R by unfold swing;positivity)
  unfold mergeCost
  linarith only [h₂,ht,mul_le_of_le_one_left
    (norm_nonneg (Z 0 (clean (Halo.grow Y n) * V * Gm v))) hdec]


end Charge
end Hubbard.Electron
