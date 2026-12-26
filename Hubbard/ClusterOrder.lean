module

public import Hubbard.ShortInsert

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record
namespace Branch
variable {I : Type} [Fintype I] {M : Submonoid (I → ℂ)} {a b : ℝ}
    {F G : I → Operator X}

open Charge Charge.Mask Signal
variable {Λ : Lattice X} {A B : Operator X} {i j : X} {Y : Finset X} {d : ℕ}
open Exchange
variable {o : Ordering X} {P : Operator X}
variable {Z : Finset X}
open Support
variable {r e t u : ℝ}
variable {H Q : Operator X}
variable {p q w : Stamp} {L R : Sheet I X}
variable {C : ℝ} {z : I → ℂ}
local notation "Γ" => globalSign X
variable {U V : I × Face → Operator X} {x : ℂ} {N : ℝ}
    {ℓ : Operator X →L[ℝ] ℝ}
namespace Exterior
variable {D : Exterior Λ H Y I}
open Set
variable {l m : ℝ → Sheet I X} {A₀ A₁ : Operator X}
    {g : ℝ → Operator X} {s : ℝ}
variable {T : ℝ} {W : Operator X →L[ℝ] ℝ}

variable {τ : Timing} {k : ℕ} {f : Stamp} {J : Sheet I X}

variable {ι : Type} {S : Finset ι} {Y₀ : ι → Finset X} {Q₀ : ι → Operator X}

theorem Cluster.family (hbase : Estimate Λ H 1 ∅ p q 1)
    (hp : p.2 = false) (hq : q.2 = true)
    (hl : τ.before (3*τ.depth) ≤ prior.1-p.1) (hr : τ.after (3*τ.depth) ≤ q.1-prior.1)
    (hH : Commute Γ H) (hreal : cc H = H) (hb : 1 ≤ b) (ht : 0 < t) (hw : t*b ≤ 1)
    (hd : Set.PairwiseDisjoint (↑S) Y₀)
    (hc : ∀ i ∈ S, Cluster Λ H τ t b (Y₀ i) (Q₀ i)) :
    Estimate Λ H (exp (t • ∑ i ∈ S, Q₀ i)) (S.biUnion Y₀) p q
      (Real.exp (S.card * (3*(t*b)^2))) := by
  let +nondep : NormedAlgebra ℚ (Op (Mode X)) := .restrictScalars ℚ ℝ _
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,smul_zero,exp_zero,Finset.biUnion_empty,Finset.card_empty,
      Nat.cast_zero,zero_mul,Real.exp_zero]
    intro I _ M z a L ha hroom hrib
    exact hbase ha hroom hrib
  | @insert i S hi ih =>
    have hg := hc i (Finset.mem_insert_self ..)
    have hf := fun j (hj : j ∈ S) => hc j (Finset.mem_insert_of_mem hj)
    have hy : Disjoint (Y₀ i) (S.biUnion Y₀) := by
      apply (Finset.disjoint_biUnion_right ..).mpr
      intro j hj
      exact hd (Finset.mem_insert_self i S) (Finset.mem_insert_of_mem hj) (by grind)
    have hd' : Set.PairwiseDisjoint (↑S) Y₀ :=
      fun _ hj _ hk hjk => hd (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hjk
    have hs : Protect (spinOrder X) (Y₀ i) (∑ j ∈ S, Q₀ j) := by
      intro k hk v l
      exact Commute.sum_left _ _ _ fun j hj =>
        (hf j hj).shield ((Finset.disjoint_biUnion_right ..).mp hy j hj).symm k hk v l
    have hm := ((hg.localOp _ hs).symm.smul_left t).smul_right t
    have hz : Protect (spinOrder X) (Y₀ i) (exp (t • ∑ j ∈ S, Q₀ j)) :=
      fun k hk v l => ((hs k hk v l).smul_left t).exp_left
    have hk : Commute Γ (exp (t • ∑ j ∈ S, Q₀ j)) :=
      ((Commute.sum_right _ _ _ fun j hj => (hf j hj).sign).smul_right t).exp_right
    rw [Finset.biUnion_insert,Finset.sum_insert hi,smul_add,exp_add_of_commute hm,
      Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.exp_add]
    intro I _ M z a L ha hroom hrib
    exact add_slot (ih hd' hf) (Real.exp_pos _) hp hq hl hr hy hz hH hk hreal
      hg.cost (hg.shield hy) hb ht hw hg.price ha hroom hrib

theorem shifted_real (Λ : Lattice X) (o : Ordering X) (r u e : ℝ) :
    cc (Current.shifted Λ o r u e) = Current.shifted Λ o r u e := by
  simp only [Current.shifted,centered,Electron.H,hopping,link,doublons,N,n,
    Electron.size,cc_smul,cc_bilinear,map_add,map_sub,map_mul,map_sum,map_one,
    map_div₀,map_neg,map_ofNat,map_natCast,Complex.conj_ofReal]

theorem Cluster.order
    (hgen : (generator Λ r 1 e).PosSemidef)
    (hH : IsSelfAdjoint (Current.shifted Λ (spinOrder X) r 1 e))
    (ha : 0 ≤ a) (hl : τ.before (3*τ.depth) ≤ a) (hr : τ.after (3*τ.depth) ≤ a)
    (hb : 1 ≤ b) (ht : 0 < t) (hw : t*b ≤ 1)
    (hd : Set.PairwiseDisjoint (↑S) Y₀)
    (hc : ∀ i ∈ S, Cluster Λ (Current.shifted Λ (spinOrder X) r 1 e) τ t b (Y₀ i) (Q₀ i))
    (hs : IsSelfAdjoint (∑ i ∈ S, Q₀ i)) :
    t • (∑ i ∈ S, Q₀ i) ≤ (S.card * (3*(t*b)^2)) • (1 : Operator X) +
      (2*a) • Current.shifted Λ (spinOrder X) r 1 e := by
  have hm := Estimate.sandwich (Cluster.family (Estimate.base ∅ (-a,false) (a,true) hgen) rfl rfl
    (by simpa [prior] using hl : τ.before (3*τ.depth) ≤ prior.1-(-a,false).1)
    (by simpa [prior] using hr : τ.after (3*τ.depth) ≤ (a,true).1-prior.1)
    (global_hamiltonian ..) (shifted_real ..) hb ht hw hd hc) ha ha
  have he := hm
  simp only [heat,Flow.U,smul_neg] at he
  have hz := Pressure.log_bound (IsSelfAdjoint.smul (show IsSelfAdjoint a by simp [isSelfAdjoint_iff]) hH)
    (IsSelfAdjoint.smul (show IsSelfAdjoint t by simp [isSelfAdjoint_iff]) hs) he
  rwa [Algebra.algebraMap_eq_smul_one,← add_smul,← two_mul] at hz

end Exterior

end Branch
end Record
end Hubbard.Electron
