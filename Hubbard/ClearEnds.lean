module

public import Hubbard.Remnant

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



theorem Clears.truncate (h : Clears he ω (Halo.grow Y n) T r δ q W)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hs : Priced he ω Y n d 1 q J R W)
    (hV : Circuit ω Λ (Halo.grow Y n) d V)
    (l : List (Site L)) (hl : ∀ p ∈ l, p ∈ Halo.grow Y n) :
    ‖W V - W (V * tag l)‖ ≤ (l.length:ℝ) * (δ + burst r J q * R) := by
  induction l generalizing V with
  | nil => simp [tag]
  | cons i l ih =>
    have hi := hl i (by simp)
    rw [tag_cons,← mul_assoc,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm (_ * (_ + _)) (δ + _)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (W (V * good i)) _).trans (add_le_add ?_ ?_)
    · rw [← map_sub,good,mul_sub,mul_one,sub_sub_cancel]
      exact h.defect hw hR hi hV hs
    exact ih (hV.mul (.mask (.singly hi))) fun p hp => hl p (List.mem_cons_of_mem _ hp)

theorem Clears.right_clean (h : Clears he ω (Halo.grow Y n) T r δ q W)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hs : Priced he ω Y n d 1 q J R W)
    (hV : Circuit ω Λ (Halo.grow Y n) d V) :
    ‖W V - W (V * clean (Halo.grow Y n))‖ ≤
      ((Halo.grow Y n).card:ℝ) * (δ + burst r J q * R) := by
  simpa only [clean,Finset.length_toList] using
    h.truncate hw hR hs hV (Halo.grow Y n).toList (by simp)



theorem Clears.left_clean (h : Clears he ω (Halo.grow Y n) T r δ q (backwards W))
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hs : Priced he ω Y n d 1 q J R W)
    (hV : Circuit ω Λ (Halo.grow Y n) d V) :
    ‖W V - W (clean (Halo.grow Y n) * V)‖ ≤
      ((Halo.grow Y n).card:ℝ) * (δ + burst r J q * R) := by
  simpa only [backwards_apply,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,clean_adj]
    using h.right_clean hw hR hs.adjoint hV.adjoint

theorem Clears.both_clean (h : Clears he ω (Halo.grow Y n) T r δ q W)
    (hg : Clears he ω (Halo.grow Y n) T r δ q (backwards W))
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hs : Priced he ω Y n d 1 q J R W)
    (hV : Circuit ω Λ (Halo.grow Y n) d V) :
    ‖W V - W (clean (Halo.grow Y n) * V * clean (Halo.grow Y n))‖ ≤
      2 * ((Halo.grow Y n).card:ℝ) * (δ + burst r J q * R) := by
  rw [mul_assoc 2,two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
    (add_le_add (hg.left_clean hw hR hs hV)
      (h.right_clean hw hR hs ((Circuit.mask (.clean _)).prefix hV rfl)))



theorem Clears.of_insertion (ht : 0 ≤ T) (hr : |r| * price 24 q ≤ 1/8)
    (h : ∀ p ∈ Ω, ∀ d, ∀ B, Circuit ω Λ Ω d B →
      ∃ U : ℝ → Operator (Site L) →L[ℝ] E,
        Insertion he ω p U (fun _ _ => 0) T r e 0 24 q ∧
        ∀ A, U T A = W (B * ((lower ω p)ᴴ * A))) :
    Clears he ω Ω T r (loss T r q) q W := by
  intro p hp d B hB
  obtain ⟨U,hU,heq⟩ := h p hp d B hB
  simpa only [heq,Tree.err,mul_zero,add_zero,loss,remnant] using hU.replace ht le_rfl hr



open scoped ComplexOrder
variable {s t : ℝ}

omit [CompleteSpace E] in
theorem Clears.from_right (hk : (K he ω r e).PosSemidef)
    (ht : 0 ≤ T) (hr : |r| * price 24 q ≤ 1/8)
    (hf : ∀ Z, ‖W Z‖ ≤ ‖Z * heat (K he ω r e) T‖) :
    Clears he ω Ω T r (loss T r q) q W := by
  intro p hp d B hB
  refine (hf _).trans ?_
  rw [remnant,mul_assoc,mul_assoc]
  have h₁ := (Circuit.lowering (o:=ω) (G:=Λ) hp).adjoint.boundary.2.1
  exact (Bound.mul hB.boundary.2.1 (Bound.mul h₁ (pass_replace hk p ht hr))).trans_eq
    (by rw [one_mul,one_mul])

omit [CompleteSpace E] in
theorem Clears.from_surround (hk : (K he ω r e).PosSemidef)
    (ht : 0 ≤ T) (hr : |r| * price 24 q ≤ 1/8) (hs : T ≤ s) (hu : T ≤ t)
    (hf : ∀ Z, ‖W Z‖ ≤ ‖surround (K he ω r e) s t Z‖) :
    Clears he ω Ω T r (loss T r q) q W ∧
      Clears he ω Ω T r (loss T r q) q (backwards W) := by
  let H := heat (K he ω r e)
  constructor
  · apply Clears.from_right hk ht hr
    intro Z
    refine (hf Z).trans ?_
    change ‖H s * Z * H t‖ ≤ _
    rw [mul_assoc]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (contraction_time hk (ht.trans hs))).trans (later hk hu _))
  apply Clears.from_right hk ht hr
  intro Z
  refine (hf Zᴴ).trans ?_
  change ‖heat _ s * Zᴴ * heat _ t‖ ≤ _
  rw [← Matrix.l2_opNorm_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,heat_adj hk,heat_adj hk]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (contraction_time hk (ht.trans hu))).trans (later hk hs _))


end Charge
end Hubbard.Electron
