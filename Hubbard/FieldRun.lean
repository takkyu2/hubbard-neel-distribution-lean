module

public import Hubbard.MaskedSplit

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



variable {z : ℂ}

theorem Mask.Product.scaled (h : Mask.Product S A) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Mask.Product S (z • A) := by
  simpa only [Matrix.smul_mul,one_mul] using (Mask.Product.constant z hz).mul h

/-- A diagonal contraction acting for time t.  The states Ψ_s have no
diagonal field on this interval. They are used only to bound insertions of
positive order via the split interval. -/
structure FieldRun (he : Even (L+3)) (ω : Ordering (Site L)) (Y : Finset (Site L))
    (n q : ℕ) (t T r e δ J R c : ℝ) (Gm : ℝ → Operator (Site L))
    (z : ℂ) (W : Operator (Site L) →L[ℝ] E)
    (Z : ℝ → Operator (Site L) →L[ℝ] E) : Prop where
  origin : Z 0 = W
  last : ‖Z t (z • 1)‖ ≤ c
  path : MaskPath (Halo.grow Y n) t Gm
  split : ∀ s ∈ Icc 0 t, ∃ Ψ,
    MaskedSplit he ω Y n q s T r e δ Gm (Z s) Ψ ∧ Priced he ω Y n 0 1 (q+1) J R Ψ
  move : ∀ s ∈ Icc 0 t, HasDerivAt (fun u => Z u (z • Gm (t-u)))
    (-(Z s (bracket (K he ω r e) (z • Gm (t-s))))) s



variable [CompleteSpace E]

theorem FieldRun.estimate (h : FieldRun he ω Y n q t T r e δ J R c Gm z W Z)
    (hz : ‖z‖ ≤ 1) (hv : 0 ≤ t)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (ht : 1 ≤ J^q * R)
    (ha : Affordable he (Halo.grow Y (n+1+q)) t r J δ R q) :
    ‖W (z • Gm t)‖ ≤ c + swing he (Halo.grow Y n) r (2*J) R * t := by
  let f (s : ℝ) := Z s (z • Gm (t-s))
  let g (s : ℝ) := -(Z s (bracket H₀ (z • Gm (t-s))))
  have hg (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖g s‖ ≤ swing he (Halo.grow Y n) r (2*J) R := by
    obtain ⟨Ψ,hp,hq⟩ := h.split s hs
    have hG := (h.path.of_sub (right_mem_Icc.mpr hv) hs).scaled hz
    have := zero_le_one.trans hw.scale
    unfold g
    rw [norm_neg,aligned_field_motion he r e hG ω]
    exact impulse_bound r (by positivity) hR (.mask hG) (hp.bound h.path hs hw hR ht ha hq)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (f':=g) (fun s hs => (h.move s hs).hasDerivWithinAt)
    hg (convex_Icc ..) (right_mem_Icc.mpr hv) (left_mem_Icc.mpr hv)
  simp only [f,sub_self,sub_zero,zero_sub,norm_neg,Real.norm_of_nonneg hv,
    h.origin,h.path.origin] at hh
  exact (norm_le_norm_sub_add ..).trans ((add_le_add hh h.last).trans_eq (add_comm ..))

theorem FieldRun.project (h : FieldRun he ω Y n q t T r e δ J R c Gm z W Z)
    (hz : ‖z‖ ≤ 1) (hv : 0 ≤ t)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (ht : 1 ≤ J^q * R)
    (ha : Affordable he (Halo.grow Y (n+1+q)) t r J δ R q)
    (hh : Clears he ω (Halo.grow Y n) T r δ q (backwards W))
    (hs : Priced he ω Y n 0 1 q J R W) :
    ‖W (clean (Halo.grow Y n) * (z • Gm t))‖ ≤ c +
      ((Halo.grow Y n).card * (δ + burst r J q * R) + swing he (Halo.grow Y n) r (2*J) R * t) := by
  have h₀ := hh.left_clean hw hR hs (.mask ((h.path.mask _ (right_mem_Icc.mpr hv)).scaled hz))
  rw [norm_sub_rev] at h₀
  exact (norm_le_norm_sub_add ..).trans
    ((add_le_add h₀ (h.estimate hz hv hw hR ht ha)).trans_eq (by ring))


end Charge
end Hubbard.Electron
