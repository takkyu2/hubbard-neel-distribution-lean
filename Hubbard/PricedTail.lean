module

public import Hubbard.AtomicLayers
public import Hubbard.TreePrices
public import Hubbard.FirstMode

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



/-- Only orders from m up to q-1 will be tested at the end of the time interval. -/
def Priced (he : Even (L+3)) (ω : Ordering (Site L)) (Y : Finset (Site L))
    (n d m q : ℕ) (J R : ℝ) (W : Operator (Site L) →L[ℝ] E) : Prop :=
  ∀ l, m ≤ l → l < q → ∀ k ≤ d+l, ∀ B,
    Circuit ω (squareBox he) (Halo.grow Y (n+l)) k B → ‖W B‖ ≤ J^l * R

omit [CompleteSpace E] in
theorem Priced.test (h : Priced he ω Y n d m q J R W) (hJ : 0 ≤ J) (hR : 0 ≤ R)
    {l : ℕ} (hl : m ≤ l) (hu : l < q)
    (hv : Spend ω Λ (Halo.grow Y (n+l)) (d+l) V b) :
    ‖W V‖ ≤ b * (J^l * R) :=
  hv.norm_map W.toLinearMap (by positivity) (h l hl hu)

omit [CompleteSpace E] in
theorem Priced.branch (h : Priced he ω Y n 0 m q J R W) (hJ : 0 ≤ J) (hR : 0 ≤ R)
    (hp : p ∈ Halo.grow Y n) (w : Path L) (hl : m ≤ w.length) (hu : w.length < q) :
    ‖W (nested ω Λ p w)‖ ≤ (tree he p (24*J)).weight w * R := by
  have hh := h.test (V:=nested ω Λ p w) (b:=24^w.length) hJ hR hl hu (by simpa using nested_grow he ω hp w)
  simpa only [tree,abs_of_nonneg (show 0 ≤ 24*J by positivity),mul_pow,mul_assoc] using hh



theorem Priced.tail (h : Priced he ω Y n 0 m q J R W) (hJ : 0 ≤ J) (hR : 0 ≤ R)
    (hp : p ∈ Halo.grow Y n) (hm : m ≤ q) (ht : 0 ≤ T)
    (hr : |r| * price (24*J) q ≤ 1/4) :
    ‖W (correction he ω p T r q - correction he ω p T r m)‖ ≤
      (4 * (|r| * price (24*J) q))^m * R := by
  have hh := Tree.price_tail (i:=[]) (v:=fun w => W (nested ω Λ p w))
    (tree_cost he p (24*J) q) (price_nonneg ..) hr hR hm (by simp [tree])
    (fun w hl hu _ => h.branch hJ hR hp w (by simpa [tree] using hl)
      (by simpa [tree] using hu)) T ⟨ht,le_rfl⟩
  rw [map_sub,correction,correction,← predict_base he ω p (24*J) T r q [],
    ← predict_base he ω p (24*J) T r m [],Tree.predict_map,Tree.predict_map]
  simpa only [tree,List.length_nil,pow_zero,one_mul] using hh



omit [CompleteSpace E] in
theorem Priced.prefix (h : Priced he ω Y n d m q J R W)
    (hV : Circuit ω Λ (Halo.grow Y n) d V) :
    Priced he ω Y n 0 m q J R (W.comp (ContinuousLinearMap.mul ℝ _ V)) := by
  intro l hl hu k hk B hb
  exact h l hl hu _ (Nat.add_le_add_left (by simpa using hk : k ≤ l) d) _
    ((hV.mono (Halo.grow_mono _ (Nat.le_add_right ..))).mul hb)

omit [CompleteSpace E] in
theorem Priced.adjoint (h : Priced he ω Y n d m q J R W) :
    Priced he ω Y n d m q J R (W.comp (starL' ℝ).toContinuousLinearMap) :=
  fun l hl hu k hk _B hb => h l hl hu k hk _ hb.adjoint

omit [CompleteSpace E] in
theorem Priced.later (h : Priced he ω Y n d m q J R W) {u : ℕ} (hu : m ≤ u) :
    Priced he ω Y n d u q J R W :=
  fun l hl => h l (hu.trans hl)



def remnant (he : Even (L+3)) (ω : Ordering (Site L)) (p : Site L) (T r : ℝ) (q : ℕ) :=
  (lower ω p)ᴴ * (lower ω p - correction he ω p T r q)

theorem remnant_one (he : Even (L+3)) (ω : Ordering (Site L)) (p : Site L) (T r : ℝ) :
    remnant he ω p T r 1 = bad p := by
  simp [remnant,correction,ChargeFlow.first,tree,depth]
  norm_num
  exact lower_sq ..

theorem remnant_two (he : Even (L+3)) (ω : Ordering (Site L)) (p : Site L) (T r : ℝ) :
    remnant he ω p T r 2 = firstResidual he ω p T r :=
  (reset_eq ..).symm



theorem Priced.remnant_diff (h : Priced he ω Y n d m q J R W) (hJ : 0 ≤ J) (hR : 0 ≤ R)
    (hp : p ∈ Halo.grow Y n) (hm : m ≤ q) (ht : 0 ≤ T)
    (hr : |r| * price (24*J) q ≤ 1/4) (hV : Circuit ω Λ (Halo.grow Y n) d V) :
    ‖W (V * remnant he ω p T r m) - W (V * remnant he ω p T r q)‖ ≤
      (4 * (|r| * price (24*J) q))^m * R := by
  have hg := h.prefix (hV.mul (Circuit.lowering hp).adjoint)
  rw [← map_sub,← mul_sub,remnant,remnant,← mul_sub,sub_sub_sub_cancel_left,← mul_assoc]
  exact hg.tail hJ hR hp hm ht hr


end Charge
end Hubbard.Electron
