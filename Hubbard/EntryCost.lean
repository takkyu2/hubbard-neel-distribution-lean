module

public import Hubbard.PhysicalPath
public import Hubbard.Composite
public import Hubbard.HopCost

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

/-- Cost of a deterministic (branch-independent) insertion in a record sum. -/
def Entry (Λ : Lattice X) (A : Operator X) (a : ℝ) :=
  ∀ (I : Type) (_ : Fintype I) (M : Submonoid (I → ℂ)),
    Safe M (fun _ => act (shiba Λ (spinOrder X))ᴴ A) a

theorem Entry.physical (h : Entry Λ A 1) :
    Physical Λ M (fun _ => A) := h I inferInstance M

theorem Entry.of_pair {T S : Op X} (ht : ‖cp T‖ ≤ 1) (hs : ‖cp S‖ ≤ 1)
    (he : act (shiba Λ (spinOrder X)) (twoLeg T S) = A) :
    Entry Λ A 1 := by
  intro I _ M
  rw [← he,Current.move_back (shiba_gate ..)]
  exact (Simple.pair ht hs).safe

theorem Entry.one : Entry Λ 1 1 :=
  fun _ _ M => Physical.one (Λ:=Λ) (M:=M)

theorem Entry.mul (h : Entry Λ A a) (g : Entry Λ B b) :
    Entry Λ (A*B) (a*b) := by
  intro I _ M
  rw [(shiba_gate ..).adj.act_mul]
  exact (h I inferInstance M).mul (g I inferInstance M)

theorem Entry.prod (h : Entry Λ A 1) (g : Entry Λ B 1) : Entry Λ (A*B) 1 := by
  simpa using h.mul g

theorem Entry.smul (h : Entry Λ A a) (z : ℂ) :
    Entry Λ (z • A) (‖z‖*a) := by
  intro I _ M
  rw [act_smul]
  exact (h I inferInstance M).smul z

theorem Entry.add (h : Entry Λ A a) (g : Entry Λ B b) :
    Entry Λ (A+B) (a+b) := by
  intro I _ M
  rw [act_add]
  exact (h I inferInstance M).add (g I inferInstance M)

theorem Entry.mono (h : Entry Λ A a) (hab : a ≤ b) : Entry Λ A b :=
  fun I _ M => (h I inferInstance M).mono hab

theorem Entry.rsmul (h : Entry Λ A a) (z : ℝ) : Entry Λ (z • A) (|z| * a) := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,Complex.coe_smul] using h.smul (z:ℂ)

theorem Entry.mix (h : Entry Λ A 1) (g : Entry Λ B 1) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    Entry Λ (t • A + (1-t) • B) 1 := by
  refine ((h.rsmul t).add (g.rsmul (1-t))).mono ?_
  rw [abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  linarith

theorem Entry.sum {P : I → Operator X} {w : I → ℝ} (hp : ∀ i, Entry Λ (P i) (w i)) :
    Entry Λ (∑ i, P i) (∑ i, w i) := by
  intro J _ M Q c hc hq
  have hh : (fun _ : J => act (shiba Λ (spinOrder X))ᴴ (∑ i, P i)) =
      ∑ i, fun _ : J => act (shiba Λ (spinOrder X))ᴴ (P i) := by
    funext j
    simp only [act_sum,Finset.sum_apply]
  rw [hh,map_sum,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun i _ => hp i J inferInstance M Q c hc hq

omit [Fintype X] in
theorem cp_adj (T : Op X) : (cp T)ᴴ = cp Tᴴ := by
  ext i j : 1
  simp [cp,Matrix.conjTranspose_apply]

theorem cp_gate {T : Op X} (ht : IsGate T) : ‖cp T‖ ≤ 1 :=
  (Bound.gate (U:=cp T) (by rw [IsGate,cp_adj,← cp_mul,show Tᴴ * T = 1 from ht,cp_one])).le

theorem cp_letter (o : Order X) (i : X) (b : Bool) : ‖cp (c o i b)‖ ≤ 1 := by
  have hp : c o i b * c o i (!b) * c o i b = c o i b := by
    have hh := congrArg (fun x => x*c o i b) (car o i i b (!b))
    simp only [add_mul,mul_assoc (c o i (!b)),c_nil,mul_zero,add_zero] at hh
    simpa using hh
  have h : IsStarProjection (star (cp (c o i b)) * cp (c o i b)) := by
    refine ⟨?_,IsSelfAdjoint.star_mul_self _⟩
    rw [IsIdempotentElem,Matrix.star_eq_conjTranspose,cp_adj,c_adj,
      mul_assoc,← mul_assoc (cp (c o i b)),← cp_mul,← cp_mul,hp]
  have hh := IsStarProjection.norm_le _ h
  rw [CStarRing.norm_star_mul_self] at hh
  nlinarith

theorem majorana_gate (o : Order X) (i : X) : IsGate (c o i true + c o i false) := by
  have hh : (c o i true + c o i false)ᴴ = c o i true + c o i false := by
    simp [c_adj,add_comm]
  rw [IsGate,hh,add_mul,mul_add,mul_add,c_nil,c_nil,zero_add,add_zero,car,ite_eq_left (by simp)]

end Branch
end Record
end Hubbard.Electron
