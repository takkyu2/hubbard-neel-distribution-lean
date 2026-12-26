module

public import Hubbard.GlobalSign
public import Hubbard.Permitted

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

/-- A zero-time exterior insertion must commute with individual local letters. -/
def Protect (o : Ordering X) (Y : Finset X) (A : Operator X) :=
  ∀ i ∈ Y, ∀ s b, Commute A (c o (i,s) b)

theorem Protect.mono (h : Protect o Y A) (hg : Z ⊆ Y) : Protect o Z A :=
  fun i hi => h i (hg hi)

theorem Protect.mul (h : Protect o Y A) (g : Protect o Y B) : Protect o Y (A*B) :=
  fun i hi s b => (h i hi s b).mul_left (g i hi s b)

theorem Protect.cc (h : Protect o Y A) : Protect o Y (Signal.cc A) := by
  intro i hi s b
  simpa only [Commute,SemiconjBy,map_mul,cc_c] using congrArg Signal.cc (h i hi s b).eq

theorem Protect.bil (h : Protect o Y A) (hi : i ∈ Y) (hj : j ∈ Y) (s b : Bool) :
    Commute A (bilinear o i s j b) :=
  (h i hi s true).mul_right (h j hj b false)

theorem Protect.single (h : Protect o Y A) (hi : i ∈ Y) (s : Bool) :
    Commute A (Record.single o i s) :=
  (h.bil hi hi s s).mul_right ((Commute.one_right _).sub_right (h.bil hi hi (!s) (!s)))

theorem Protect.site (h : Protect o Y A) (hi : i ∈ Y) {f : Charge.Mask.Table} (hf : Contract f) :
    Commute A (atSite i f) := by
  induction hf with
  | split u v hu hv =>
    rw [← site_mul i (fun a _ => u a) (fun _ b => v b),up_number o,down_number o]
    have hn (s) : Commute A (n o i s) := h.bil hi hi s s
    exact (((hn _).smul_right _).add_right (((Commute.one_right _).sub_right
      (hn _)).smul_right _)).mul_right (((hn _).smul_right _).add_right
        (((Commute.one_right _).sub_right (hn _)).smul_right _))
  | @mix f g _ _ t ht ih ig =>
    have he : atSite i (fun a b => t • f a b + (1-t) • g a b) =
        t • atSite i f + (1-t) • atSite i g := by
      ext σ τ : 1
      by_cases h : σ = τ <;> simp [atSite,h]
    rw [he]
    exact (ih.smul_right _).add_right (ig.smul_right _)

theorem Protect.mask (h : Protect o Y A) (g : Charge.Mask.Product Y B) :
    Commute A B := by
  induction g with
  | constant z _ => exact (Commute.one_right _).smul_right _
  | site hi _ hf => exact h.site hi hf
  | mul _ _ ih ig => exact ih.mul_right ig

theorem Protect.circuit (h : Protect o Y A) (g : Charge.Circuit o Λ Y d B) : Commute A B := by
  induction g with
  | mask hB => exact h.mask hB
  | flip hi => exact (h _ hi _ _).add_right (h _ hi _ _)
  | step hx hy _ => exact h.bil hy hx _ _
  | mul _ _ ih ig => exact ih.mul_right ig

theorem Protect.spend (h : Protect o Y A) (g : Spend o Λ Y d B a) : Commute A B := by
  obtain ⟨J,_,w,v,hw,_,rfl⟩ := g
  apply Commute.sum_right
  intro j _
  obtain ⟨_,_,hh⟩ := hw j
  exact (h.circuit hh).smul_right _

theorem Protect.patch (h : Protect o Y A) (g : Patch o Λ Y B) : Commute A B :=
  h.spend g.price.choose_spec

end Branch
end Record
end Hubbard.Electron
