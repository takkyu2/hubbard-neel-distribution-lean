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



theorem Affordable.mk_of_card
    (he : Even (L+3)) (hw : Window T r J δ q) (ht : 0 ≤ t) (hR : 0 ≤ R)
    (he₀ : (Ω.card:ℝ) * δ ≤ R/4)
    (he₁ : (Ω.card:ℝ) * (burst r J q + 32 * t * |r| * J) ≤ 1/4) :
    Affordable he Ω t r J δ R q := by
  intro S hS M hM
  have hn := hR.trans hM
  have hJ := zero_le_one.trans hw.scale
  have hD := hw.error
  have hB := burst_nonneg r J q
  have hu : ((touch he S).card:ℝ) ≤ (S.card:ℝ) * 4 := by exact_mod_cast touch_le he S
  have hs : (S.card:ℝ) ≤ (Ω.card:ℝ) := by exact_mod_cast Finset.card_le_card hS
  calc
    mergeCost he S t r J δ M q ≤
        (Ω.card:ℝ) * (δ + burst r J q * M) +
          |r| * (((Ω.card:ℝ)*4) * (8 * (J * M))) * t := by
      unfold mergeCost swing
      have := hu.trans (mul_le_mul_of_nonneg_right hs (by norm_num))
      gcongr
    _ = (Ω.card:ℝ) * δ + ((Ω.card:ℝ) * (burst r J q + 32*t*|r| * J)) * M := by ring
    _ ≤ M/2 := by linarith only [he₀,hM,mul_le_mul_of_nonneg_right he₁ hn]

theorem Affordable.mono (h : Affordable he Ω t r J δ R q)
    {U : Finset (Site L)} (hu : U ⊆ Ω) {M : ℝ} (hM : R ≤ M) :
    Affordable he U t r J δ M q :=
  fun _ hs _ hx => h _ (hs.trans hu) _ (hM.trans hx)



theorem spin_price (hV : Circuit ω Λ (Halo.grow Y n) d V) (hA : Aligned V) :
    Spend ω Λ (Halo.grow Y (n+1)) (d+2) (bracket Hs V)
      (((touch he (Halo.grow Y n)).card:ℝ) * 32) := by
  have heq : bracket Hs V =
      -∑ a ∈ touch he (Halo.grow Y n), bracket (unperturbed ω a.1 (tip Λ a)) V := by
    have hb : bracket Hs V = -bracket (Exchange.sum Λ (unperturbed ω)) V :=
      by rw [spinGenerator,bracket,bracket,neg_mul,mul_neg];abel
    rw [hb,Exchange.sum,sum_bracket]
    congr 1
    exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha =>
      sub_eq_zero.mpr ((near_support he hV.boundary.2.2).full hA ha)).symm
  rw [heq]
  apply Spend.neg
  refine Spend.sum _ fun a ha => ?_
  have h₁ := first_price (ω:=ω) ha
  have h₂ := hV.mono (Halo.grow_mono Y (Nat.le_succ n))
  have h₃ := (h₁.adjoint.mul h₁).comm h₂.spend
  rw [Nat.add_comm (1+1)] at h₃
  exact h₃.bound (by norm_num)



/-- An observation with two ordered slots, separated by s. At zero separation
the product is the original noncommutative product. -/
structure TwoSlots (he : Even (L+3)) (ω : Ordering (Site L)) (Ω : Finset (Site L))
    (t T r e δ : ℝ) (q : ℕ) (W : Operator (Site L) →L[ℝ] E)
    (F : ℝ → Operator (Site L) →L[ℝ] Operator (Site L) →L[ℝ] E) : Prop where
  origin : ∀ A B, F 0 A B = W (A * B)
  move : ∀ k B, Circuit ω (squareBox he) Ω k B →
    Corridor he ω Ω t T r e δ q (fun z => (F z).flip B)

theorem TwoSlots.merge
    (h : TwoSlots he ω Ω t T r e δ q W F)
    (hΩ : Halo.grow Y (n+(q+q)) ⊆ Ω)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (ht : 1 ≤ J^q * R)
    (ha : Affordable he Ω t r J δ R q)
    (hs : Priced he ω Y n (d+l) 0 q J R W)
    (hB : Circuit ω Λ (Halo.grow Y n) l V) :
    ∀ s ∈ Icc 0 t, Priced he ω Y n d 0 (q+q) J (2*R) ((F s).flip V) := by
  have hR' : R ≤ 2*R := by linarith
  have hh := (h.move _ _ (hB.mono ((Halo.grow_mono Y (Nat.le_add_right ..)).trans hΩ))).mono hΩ
  refine hh.merge hw (hR.trans hR') (ht.trans (mul_le_mul_of_nonneg_left hR'
    (pow_nonneg (zero_le_one.trans hw.scale) q)))
    (ha.mono ((Halo.grow_mono _ (by omega)).trans hΩ) hR') ?_
  intro m hm hu k hk A hA
  rw [ContinuousLinearMap.flip_apply,h.origin,show 2*R/2 = R by ring]
  exact hs m hm hu _ (show k+l ≤ d+l+m by omega) _
    (hA.mul (hB.mono (Halo.grow_mono Y (Nat.le_add_right ..))))



theorem TwoSlots.transfer
    (h : TwoSlots he ω (Halo.grow Y (n+4*q)) t T r e δ q W F)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (ht : 1 ≤ J^q * R)
    (ha : Affordable he (Halo.grow Y (n+4*q)) t r J δ R q)
    (hs : Priced he ω Y n d 1 (3*q) J R W)
    (hA : Circuit ω Λ (Halo.grow Y n) 0 U) (hv : v ∈ Icc 0 t) :
    Priced he ω Y n d 1 (1+q+q) J (2*R) (F v U) := by
  intro l hl hu k hk B hB
  have hM := le_mul_of_one_le_left hR (one_le_pow₀ (n:=l) hw.scale)
  have hg := h.merge (d:=0) (Halo.grow_mono Y (show n+l+(q+q) ≤ n+4*q by omega)) hw
    (hR.trans hM) (ht.trans (mul_le_mul_of_nonneg_left hM (pow_nonneg (zero_le_one.trans hw.scale) q)))
    (ha.mono (Finset.Subset.refl _) hM)
    (hs.shift (v:=0) (l:=l) (u:=0+k) (q':=q) (by omega) (by omega) (by omega)) hB v hv
  have hq := hw.size
  have hh := hg 0 le_rfl (by omega) 0 le_rfl _
    (hA.mono (Halo.grow_mono Y (Nat.le_add_right ..)))
  rw [pow_zero,one_mul,ContinuousLinearMap.flip_apply] at hh
  exact hh.trans_eq (by ring)


end Charge
end Hubbard.Electron
