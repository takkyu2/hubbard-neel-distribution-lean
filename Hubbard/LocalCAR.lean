module

public import Hubbard.Distant
public import Hubbard.Halo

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

/-- The double commutant of the local CAR generators. -/
def Near (o : Ordering X) (Y : Finset X) (A : Operator X) :=
  ∀ B : Operator X, Protect o Y B → Commute B A

theorem Near.mono (h : Near o Y A) (hy : Y ⊆ Z) : Near o Z A :=
  fun _ g => h _ (g.mono hy)

theorem Near.add (h : Near o Y A) (g : Near o Y B) : Near o Y (A+B) :=
  fun _ f => (h _ f).add_right (g _ f)

theorem Near.sub (h : Near o Y A) (g : Near o Y B) : Near o Y (A-B) :=
  fun _ f => (h _ f).sub_right (g _ f)

theorem Near.mul (h : Near o Y A) (g : Near o Y B) : Near o Y (A*B) :=
  fun _ f => (h _ f).mul_right (g _ f)

theorem Near.neg (h : Near o Y A) : Near o Y (-A) := fun _ f => (h _ f).neg_right

theorem Near.adjoint (h : Near o Y A) : Near o Y Aᴴ := by
  intro B hb
  have hh : Protect o Y Bᴴ := by
    intro i hi s b
    have hp := congrArg Matrix.conjTranspose (hb i hi s (!b)).eq
    simpa only [Commute,SemiconjBy,Matrix.conjTranspose_mul,c_adj,Bool.not_not] using hp.symm
  have hp := congrArg Matrix.conjTranspose (h _ hh).eq
  simpa only [Commute,SemiconjBy,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    using hp.symm

theorem Near.conj (h : Near o Y A) : Near o Y (cc A) := by
  intro B hb
  simpa only [Commute,SemiconjBy,map_mul,cc_cc] using congrArg cc (h _ hb.cc).eq

theorem Near.heat (h : Near o Y A) (s : ℝ) : Near o Y (Charge.heat A s) :=
  fun _ f => ((h _ f).neg_right.smul_right s).exp_right

theorem Near.one : Near o Y 1 := fun _ _ => Commute.one_right _
theorem Near.zero : Near o Y 0 := fun _ _ => Commute.zero_right _

theorem Near.allowed (h : Admissible o Y A) : Near o Y A := by
  obtain ⟨w,_,rfl⟩ := h
  intro B hb
  exact Commute.sum_right _ _ _ fun i hi =>
    ((hb.single hi _).smul_right _).add_right ((hb.single hi _).smul_right _)

theorem Near.patch (h : Patch o Λ Y A) : Near o Y A := fun _ f => f.patch h
theorem Near.spend (h : Spend o Λ Y d A a) : Near o Y A := fun _ f => f.spend h
theorem Near.circuit (h : Charge.Circuit o Λ Y d A) : Near o Y A := fun _ f => f.circuit h

theorem bil_far (o : Ordering X) (hi : i ∉ Y) (hj : j ∉ Y) (s t : Bool) :
    Protect o Y (bilinear o i s j t) := by
  intro k hk v b
  have hn : (i,s) ≠ (k,v) := by grind
  have hm : (j,t) ≠ (k,v) := by grind
  rw [bilinear,create,destroy,Commute,SemiconjBy,mul_assoc,c_swap o hm,
    mul_neg,← mul_assoc,c_swap o hn,neg_mul,neg_neg,mul_assoc]

theorem Near.local_support (h : Near o Y A) : Support.In o Y A :=
  fun _ _ _ _ hi hj => (h _ (bil_far o hi hj _ _)).symm

theorem Near.term (hi : i ∈ Y) (hj : j ∈ Y) (t u : ℝ) :
    Near o Y (Support.term o t u i j) := by
  intro B hb
  apply Commute.add_right
  · apply Commute.smul_right
    apply Commute.sum_right
    intro s _
    exact (hb.bil hi hj _ _).add_right (hb.bil hj hi _ _)
  exact ((hb.single hi _).add_right (hb.single hi _)).smul_right _

variable {L : ℕ} {ω : Ordering (Site L)} {Ω : Finset (Site L)}
    {V : Operator (Site L)} {n : ℕ}

theorem Near.generator (h : Near ω (Halo.grow Ω n) V) (he : Even (L+3)) (r u e : ℝ) :
    Near ω (Halo.grow Ω (n+1)) (bracket (Current.shifted (squareBox he) ω r u e) V) := by
  have hh := Support.restrict he h.local_support r u e
  have heq (A : Operator (Site L)) : bracket A V = -bracket (-A) V := by
    simp only [bracket,neg_mul,mul_neg]
    abel
  rw [heq,hh]
  apply Near.neg
  intro B hb
  refine Commute.sum_right _ _ _ fun p hp => ?_
  obtain ⟨S,hm,hi,hj,_,hs⟩ := Halo.enlarge he (Finset.Subset.refl _) hp
  have ht := Near.term (o:=ω) hi hj r u
  have hu := h.mono hm
  exact ((ht.mul hu).sub (hu.mul ht)) _ (hb.mono hs)

end Branch
end Record
end Hubbard.Electron
