module

public import Hubbard.LetterEntry
public import Hubbard.MaskEntry
public import Hubbard.CircuitPatch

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

theorem conjugate_mask (h : Charge.Mask.Product Y A) :
    Charge.Mask.Product Y (cc A) := by
  induction h with
  | constant z hz =>
    rw [cc_smul,map_one]
    exact .constant _ (by simpa using hz)
  | @site i hi f hf =>
    have he : cc (atSite i f) = atSite i (fun a b => conj (f a b)) := by
      ext σ τ : 1
      by_cases h : σ = τ <;> simp [atSite,cc_at,h]
    rw [he]
    exact .site hi _ hf.adjoint
  | mul _ _ ih ig => rw [map_mul];exact ih.mul ig

variable {o : Ordering X}

theorem conjugate_circuit (h : Charge.Circuit o Λ Y d A) :
    Charge.Circuit o Λ Y d (cc A) := by
  induction h with
  | mask h => exact .mask (conjugate_mask h)
  | flip hi => rw [flipOne,map_add,cc_c,cc_c];exact .flip hi
  | step hx hy h => rw [rail,cc_bilinear];exact .step hx hy h
  | mul _ _ ih ig => rw [map_mul];exact ih.mul ig

theorem conjugate_spend (h : Spend o Λ Y d A a) : Spend o Λ Y d (cc A) a := by
  obtain ⟨J,_,T,w,ht,hw,rfl⟩ := h
  refine ⟨J,inferInstance,fun j => cc (T j),w,fun j => ?_,hw,?_⟩
  · obtain ⟨e,he,hc⟩ := ht j
    exact ⟨e,he,conjugate_circuit hc⟩
  simp only [map_sum,cc_rsmul]

theorem Entry.circuit (h : Charge.Circuit (spinOrder X) Λ Y d A) : Entry Λ A 1 := by
  induction h with
  | mask h => exact .mask _ h
  | flip _ => exact .flip _ _
  | step _ _ _ => exact .bilinear _ _ _ _ _
  | mul _ _ ih ig => exact ih.prod ig

theorem Entry.spend (h : Spend (spinOrder X) Λ Y d A a) : Entry Λ A a := by
  obtain ⟨J,_,T,w,ht,hw,rfl⟩ := h
  refine (Entry.sum (w:=fun i => |w i|) ?_).mono hw
  intro i
  obtain ⟨e,_,he⟩ := ht i
  simpa only [mul_one] using (Entry.circuit he).rsmul (w i)

theorem Entry.patch (h : Patch (spinOrder X) Λ Y A) : Entry Λ A 1 :=
  Entry.spend h.price.choose_spec

theorem Entry.patch_cc (h : Patch (spinOrder X) Λ Y A) : Entry Λ (cc A) 1 :=
  Entry.spend (conjugate_spend h.price.choose_spec)

end Branch
end Record
end Hubbard.Electron
