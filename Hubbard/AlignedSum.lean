module

public import Hubbard.Represent
public import Hubbard.TiltedEstimate

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY Finset
open scoped ComplexConjugate
namespace Hubbard.Electron
open Fermion
namespace Readout
open Rotations Record Record.Signal Trig
variable {X : Type} [Fintype X] {G : Lattice X} {a : Vector}
  {Y : Finset X} {H : ℕ} {b x ξ A B θ : ℝ} {f g : Space X → ℂ}

theorem Aligned.zero (h : 0 ≤ A) : Aligned G a Y H b ξ A (fun _ => 0) :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp,by simp;linarith,by simp⟩

theorem Aligned.mono (hf : Aligned G a Y H b ξ A f) (hh : A ≤ B) :
    Aligned G a Y H b ξ B f := by
  obtain ⟨I,F,v,z,hv,hz,h⟩ := hf
  exact ⟨I,F,v,z,hv,hz.trans (by gcongr),h⟩

theorem Aligned.add (hf : Aligned G a Y H b ξ A f) (hg : Aligned G a Y H b ξ B g) :
    Aligned G a Y H b ξ (A+B) (fun r => f r + g r) := by
  obtain ⟨I,F,v,z,hv,hz,rfl⟩ := hf
  obtain ⟨J,D,w,y,hw,hy,rfl⟩ := hg
  refine ⟨I ⊕ J,inferInstance,Sum.elim v w,Sum.elim z y,?_,?_,?_⟩
  · rintro (i|j)
    · exact hv i
    exact hw j
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_add]
    exact add_le_add hz hy
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem Aligned.scale (hf : Aligned G a Y H b ξ A f) (z : ℝ) :
    Aligned G a Y H b ξ (|z| * A) (fun r => (z:ℂ) * f r) := by
  obtain ⟨I,F,v,c,hv,hc,rfl⟩ := hf
  refine ⟨I,F,v,fun i => z*c i,hv,?_,?_⟩
  · simp only [abs_mul,← mul_sum,mul_left_comm (2:ℝ) |z|]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  simp only [mul_sum,Complex.ofReal_mul,mul_assoc]

theorem Aligned.sum {ι : Type} (s : Finset ι) (w : ι → ℝ) (F : ι → Space X → ℂ)
    (hf : ∀ i ∈ s, Aligned G a Y H b ξ (w i) (F i)) :
    Aligned G a Y H b ξ (∑ i ∈ s, w i) (fun r => ∑ i ∈ s, F i r) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using
      (Aligned.zero (G:=G) (a:=a) (Y:=Y) (H:=H) (b:=b) (ξ:=ξ) (le_refl (0:ℝ)))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

end Readout
end Hubbard.Electron
