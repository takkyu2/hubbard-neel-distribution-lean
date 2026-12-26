module

public import Hubbard.MaskedInterval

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



def MaskedSplit (he : Even (L+3)) (ω : Ordering (Site L)) (Y : Finset (Site L))
    (n q : ℕ) (v T r e δ : ℝ) (Gm : ℝ → Operator (Site L))
    (W Ψ : Operator (Site L) →L[ℝ] E) :=
  ∀ k ≤ 1, ∀ V, Circuit ω (squareBox he) (Halo.grow Y (n+1)) k V →
    ∃ Z : ℝ → Operator (Site L) →L[ℝ] E,
      MaskedInterval he ω (Halo.grow Y (n+1+(q+q))) v T r e δ q Gm Z ∧
      (∀ A, Z 0 A = Ψ (A * V)) ∧ Z v 1 = W V

theorem MaskPath.shorten (h : MaskPath Ω t Gm) (hv : v ≤ t) : MaskPath Ω v Gm :=
  ⟨h.origin,fun s hs => h.mask s ⟨hs.1,hs.2.trans hv⟩⟩

theorem Affordable.shorten (h : Affordable he Ω t r J δ R q)
    (hj : 0 ≤ J) (hr : 0 ≤ R) (hR : R ≤ c) (hv : v ≤ t) :
    Affordable he Ω v r J δ c q := by
  intro S hS M hM
  refine le_trans ?_ (h S hS M (hR.trans hM))
  unfold mergeCost
  have := hr.trans (hR.trans hM)
  exact add_le_add_right (mul_le_mul_of_nonneg_left hv (by unfold swing;positivity)) _



theorem aligned_field_motion (he : Even (L+3)) (r e : ℝ)
    (hg : Mask.Product Ω V) (ω : Ordering (Site L)) :
    bracket (K he ω r e) V = impulse he ω Ω r V := by
  have h : Level V 0 := by
    simpa only [one_mul] using
      Level.suffix (A:=(1:Operator (Site L))) (k:=0)
        (by simp [Level,bracket]) hg.aligned
  rw [ad_on_level he r e (Circuit.mask (G:=squareBox he) hg).boundary.2.2 h,impulse]
  simp only [Int.cast_zero,zero_div,zero_smul,zero_sub,neg_smul]



variable [CompleteSpace E]

theorem MaskedSplit.bound (h : MaskedSplit he ω Y n q v T r e δ Gm W Ψ)
    (hg : MaskPath (Halo.grow Y n) t Gm) (hv : v ∈ Icc 0 t)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (ht : 1 ≤ J^q * R)
    (ha : Affordable he (Halo.grow Y (n+1+q)) t r J δ R q)
    (hs : Priced he ω Y n 0 1 (q+1) J R Ψ) :
    ∀ k ≤ 1, ∀ V, Circuit ω Λ (Halo.grow Y (n+1)) k V → ‖W V‖ ≤ 2*J*R := by
  intro k hk V hV
  obtain ⟨Z,hZ,hh,hvZ⟩ := h k hk V hV
  have hj := zero_le_one.trans hw.scale
  have hm : R ≤ 2*J*R := le_mul_of_one_le_left hR (by linarith [hw.scale])
  have h₀ : Priced he ω Y (n+1) 0 0 q J (2*J*R/2) (Z 0) := by
    intro l _ hl j hj B hB
    have hi := hV.mono (Halo.grow_mono Y (show n+1 ≤ n+1+l by omega))
    have hA := hB.mul hi
    rw [show n+1+l = n+(l+1) by omega] at hA
    rw [hh]
    refine (hs (l+1) (by omega) (by omega) _ (by omega) _ hA).trans_eq ?_
    rw [pow_succ]
    ring
  have h₁ := hZ.merge ((hg.shorten hv.2).mono (Halo.grow_mono Y (Nat.le_succ _))) hw
    (hR.trans hm) (ht.trans (mul_le_mul_of_nonneg_left hm (by positivity)))
    (ha.shorten hj hR hm hv.2) h₀ v (right_mem_Icc.mpr hv.1)
  have h₂ := hw.size
  have h₃ := h₁ 0 le_rfl (by omega) 0 le_rfl _ (.mask (.one _))
  rwa [pow_zero,one_mul,hvZ] at h₃


end Charge
end Hubbard.Electron
