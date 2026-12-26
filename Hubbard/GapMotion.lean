module

public import Hubbard.BondPrices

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



omit [CompleteSpace E] in
theorem cooling {α C : ℝ} (ha : α ≤ 0) (hv : 0 ≤ v)
    (hd : ∀ t ∈ Icc 0 v, HasDerivAt f (α • f t + g t) t)
    (hg : ∀ t ∈ Icc 0 v, ‖g t‖ ≤ C) :
    ‖f v - Real.exp (α*v) • f 0‖ ≤ C * v := by
  let w (s) := Real.exp (α * (v-s))
  have he (s : ℝ) (hs : s ∈ Icc 0 v) : HasDerivAt (fun z => w z • f z) (w s • g s) s := by
    have hh : HasDerivAt w (w s * (-α)) s := by
      simpa [w] using (((hasDerivAt_id' s).const_sub v).const_mul α).exp
    convert hh.smul (hd s hs) using 1
    module
  have hn (s : ℝ) (hs : s ∈ Icc 0 v) : ‖w s • g s‖ ≤ C := by
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr hs.2)))).trans
        (hg _ hs)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=fun s => w s • g s) (C:=C) (fun s hs => (he s hs).hasDerivWithinAt)
    hn (convex_Icc ..) (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv)
  simpa [w,Real.norm_of_nonneg hv] using h



def swing (he : Even (L+3)) (Ω : Finset (Site L)) (r J R : ℝ) :=
  |r| * (((touch he Ω).card:ℝ) * (8 * (J * R)))

def impulse (he : Even (L+3)) (ω : Ordering (Site L)) (Ω : Finset (Site L))
    (r : ℝ) (B : Operator (Site L)) :=
  (-r) • ∑ a ∈ touch he Ω, bracket (Exchange.transfer ω a.1 (tip (squareBox he) a)) B

omit [CompleteSpace E] in
theorem impulse_bound (r : ℝ) (hJ : 0 ≤ J) (hR : 0 ≤ R)
    (hV : Circuit ω Λ (Halo.grow Y n) d V)
    (hh : ∀ k ≤ d+1, ∀ B, Circuit ω Λ (Halo.grow Y (n+1)) k B → ‖W B‖ ≤ J * R) :
    ‖W (impulse he ω (Halo.grow Y n) r V)‖ ≤ swing he (Halo.grow Y n) r J R := by
  rw [impulse,map_smul,map_sum,norm_smul,Real.norm_eq_abs,abs_neg,swing]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans ?_) (abs_nonneg _)
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun a ha =>
    (hV.hop_comm ha).norm_map W.toLinearMap (by positivity) hh

omit [CompleteSpace E] in
theorem level_motion {k : ℤ} (hv : 0 ≤ v) (hJ : 0 ≤ J) (hR : 0 ≤ R)
    (hV : Circuit ω Λ (Halo.grow Y n) d V) (hk : Level V k) (hs : k ≤ 0)
    (hd : ∀ s ∈ Icc 0 v, HasDerivAt (fun z => Z z V) (Z s (bracket H₀ V)) s)
    (hh : ∀ s ∈ Icc 0 v, ∀ l ≤ d+1, ∀ B,
      Circuit ω Λ (Halo.grow Y (n+1)) l B → ‖Z s B‖ ≤ J * R) :
    ‖Z v V - Real.exp ((k:ℝ)/2 * v) • Z 0 V‖ ≤ swing he (Halo.grow Y n) r J R * v := by
  refine cooling (α:=(k:ℝ)/2) (f:=fun t => Z t V) (g:=fun s => Z s (impulse he ω (Halo.grow Y n) r V))
    (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hs) (by norm_num)) hv ?_
    (fun s h => impulse_bound r hJ hR hV (hh s h))
  intro s h
  have hp := hd s h
  rw [ad_on_level he r e hV.boundary.2.2 hk,map_sub,map_smul] at hp
  rwa [impulse,neg_smul,map_neg,← sub_eq_add_neg]



theorem Aligned.level (h : Aligned A) : Level A 0 := by
  rw [Level,Int.cast_zero,zero_smul]
  exact sub_eq_zero.mpr (Commute.sum_left _ _ _ fun i _ => h i)

omit [CompleteSpace E] in
theorem aligned_motion (hv : 0 ≤ v) (hJ : 0 ≤ J) (hR : 0 ≤ R)
    (hV : Circuit ω Λ (Halo.grow Y n) d V) (ha : Aligned V)
    (hd : ∀ s ∈ Icc 0 v, HasDerivAt (fun z => Z z V) (Z s (bracket H₀ V)) s)
    (hh : ∀ s ∈ Icc 0 v, ∀ l ≤ d+1, ∀ B,
      Circuit ω Λ (Halo.grow Y (n+1)) l B → ‖Z s B‖ ≤ J * R) :
    ‖Z v V - Z 0 V‖ ≤ swing he (Halo.grow Y n) r J R * v := by
  simpa using level_motion hv hJ hR hV ha.level le_rfl hd hh


end Charge
end Hubbard.Electron
