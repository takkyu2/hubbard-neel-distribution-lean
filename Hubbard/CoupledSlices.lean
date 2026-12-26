module

public import Hubbard.Slices

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open Electron Electron.Record
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {A B C E : Channel M} {H K : Operator M}

def Coupled (o : Order M) (H K L P : Operator M) :=
  ∃ F G I J, Slice o F H ∧ Slice o G K ∧ Slice o I L ∧ Slice o J P ∧
    ∀ᶠ x in 𝓝[>] (0:ℝ), Grid o (F x) (G x) (I x) (J x)

variable {o} {L P H' K' L' P' : Operator M} {t : ℝ}

theorem Approx.add (h : Approx o H) (k : Approx o K) : Approx o (H+K) :=
  ⟨_,h.choose_spec.mul k.choose_spec⟩

theorem Approx.zero (o : Order M) : Approx o 0 := by
  refine ⟨fun _ => 1,rfl,?_,?_⟩
  · simpa using hasDerivAt_const (0:ℝ) (1 : Operator M)
  exact Eventually.of_forall fun _ => ⟨Good.one o,by rw [lifted_one,← cp_one]; exact .pure _⟩

theorem Approx.const (h : Approx o H) : Coupled o H H H H := by
  obtain ⟨F,h⟩ := h
  refine ⟨F,F,F,F,h,h,h,h,?_⟩
  filter_upwards [h.valid] with _ hx using hx.1.const

theorem Coupled.add (u : Coupled o H K L P) (v : Coupled o H' K' L' P') :
    Coupled o (H+H') (K+K') (L+L') (P+P') := by
  obtain ⟨_,_,_,_,h,k,l,p,hu⟩ := u
  obtain ⟨_,_,_,_,h',k',l',p',hv⟩ := v
  refine ⟨_,_,_,_,h.mul h',k.mul k',l.mul l',p.mul p',?_⟩
  filter_upwards [hu,hv] with _ hx kx using hx.mul kx

theorem Coupled.sum {ι : Type} (s : Finset ι) (a b c d : ι → Operator M)
    (h : ∀ i ∈ s, Coupled o (a i) (b i) (c i) (d i)) :
    Coupled o (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (Approx.zero o).const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Coupled.fst (h : Coupled o H K L P) : Approx o H := by
  obtain ⟨_,_,_,_,hh,_⟩ := h
  exact ⟨_,hh⟩

theorem Approx.sum {ι : Type} (s : Finset ι) (a : ι → Operator M)
    (h : ∀ i ∈ s, Approx o (a i)) : Approx o (∑ i ∈ s, a i) :=
  (Coupled.sum s a a a a fun i hi => (h i hi).const).fst

theorem Coupled.submodular (h : Coupled o H K L P) (ht : 0 < t) :
    logZ H t + logZ P t ≤ logZ K t + logZ L t := by
  obtain ⟨_,_,_,_,h,k,l,p,hg⟩ := h
  apply le_of_tendsto_of_tendsto ((h.limit ht).add (p.limit ht)) ((k.limit ht).add (l.limit ht))
  filter_upwards [(time_small ht).eventually hg] with n hn using (hn.pow n).cost_le

end Transverse
end Hubbard
