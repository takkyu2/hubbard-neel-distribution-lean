module

public import Hubbard.CircuitCompression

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



theorem Mask.Contract.adjoint {f : Table} (h : Contract f) :
    Contract (fun a b => conj (f a b)) := by
  induction h with
  | split u v hu hv =>
    simp only [map_mul]
    exact .split (conj ∘ u) (conj ∘ v) (fun a => by simpa using hu a) (fun b => by simpa using hv b)
  | mix _ _ t ht ih ig =>
    simpa only [map_add,Complex.real_smul,map_mul,Complex.conj_ofReal] using ih.mix ig t ht

theorem Mask.Product.adjoint (h : Mask.Product S A) : Mask.Product S Aᴴ := by
  induction h with
  | constant z hz =>
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one]
    exact .constant _ (by simpa using hz)
  | @site i hi f hf =>
    have he : (atSite i f)ᴴ = atSite i (fun a b => conj (f a b)) := by
      ext σ τ
      by_cases he : σ = τ
      · subst τ;simp [atSite]
      simp [atSite,he,Ne.symm he]
    rw [he]
    exact .site hi _ hf.adjoint
  | mul _ _ ih ig =>
    rw [Matrix.conjTranspose_mul];exact ig.mul ih

theorem reverse_hit (h : 0 < multiplicity G x y) : 0 < multiplicity G y x := by
  have he : multiplicity G x y = multiplicity G y x := by
    unfold multiplicity
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    unfold hits
    congr 1
    · exact propext (by tauto)
  exact he ▸ h

theorem Circuit.adjoint (h : Circuit o G S d A) : Circuit o G S d Aᴴ := by
  induction h with
  | mask h => exact .mask h.adjoint
  | flip h => rw [flip_adj];exact .flip h
  | step hx hy h => rw [rail,bilinear_adj];exact .step hy hx (reverse_hit h)
  | mul _ _ ih ig =>
    rw [Matrix.conjTranspose_mul,Nat.add_comm];exact ig.mul ih



/-- Price of a real sum of local circuits. The transport count is an upper bound. -/
def Spend (o : Ordering X) (G : Lattice X) (S : Finset X) (d : ℕ)
    (A : Operator X) (b : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → Operator X) (a : I → ℝ),
    (∀ i, ∃ m ≤ d, Circuit o G S m (w i)) ∧
    ∑ i, |a i| ≤ b ∧ (∑ i, a i • w i) = A

theorem Circuit.spend (h : Circuit o G S d A) : Spend o G S d A 1 := by
  refine ⟨Unit,inferInstance,fun _ => A,fun _ => 1,fun _ => ⟨d,le_rfl,h⟩,by simp,by simp⟩

variable {b b' c : ℝ}

theorem Spend.nonneg (h : Spend o G S d A b) : 0 ≤ b := by
  obtain ⟨I,F,w,a,_,ha,_⟩ := h
  exact le_trans (by positivity) ha

theorem Spend.bound (h : Spend o G S d A b) (hb : b ≤ b') : Spend o G S d A b' := by
  obtain ⟨I,F,w,a,hw,ha,he⟩ := h
  exact ⟨I,F,w,a,hw,ha.trans hb,he⟩

theorem Spend.lift (h : Spend o G S d A b) (hd : d ≤ m) : Spend o G S m A b := by
  obtain ⟨I,F,w,a,hw,ha,he⟩ := h
  refine ⟨I,F,w,a,?_,ha,he⟩
  intro i
  obtain ⟨n,hn,H⟩ := hw i
  exact ⟨n,hn.trans hd,H⟩

theorem Spend.mono (h : Spend o G S d A b) {U : Finset X} (hs : S ⊆ U) :
    Spend o G U d A b := by
  obtain ⟨I,F,w,a,hw,ha,he⟩ := h
  refine ⟨I,F,w,a,?_,ha,he⟩
  intro i
  obtain ⟨n,hn,H⟩ := hw i
  exact ⟨n,hn,H.mono hs⟩



theorem Spend.adjoint (h : Spend o G S d A b) : Spend o G S d Aᴴ b := by
  obtain ⟨I,F,w,a,hw,ha,rfl⟩ := h
  refine ⟨I,F,fun i => (w i)ᴴ,a,?_,ha,?_⟩
  · intro i
    obtain ⟨n,hn,H⟩ := hw i
    exact ⟨n,hn,H.adjoint⟩
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,star_trivial]

theorem Spend.scale (h : Spend o G S d A b) (z : ℝ) :
    Spend o G S d (z • A) (|z| * b) := by
  obtain ⟨I,F,w,a,hw,ha,rfl⟩ := h
  refine ⟨I,F,w,fun i => z*a i,hw,?_,?_⟩
  · simp only [abs_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  simp only [Finset.smul_sum,smul_smul]

theorem Spend.neg (h : Spend o G S d A b) : Spend o G S d (-A) b := by
  simpa using h.scale (-1)


end Charge
end Hubbard.Electron
