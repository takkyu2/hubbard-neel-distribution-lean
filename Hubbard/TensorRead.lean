module

public import Hubbard.Sheet

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion
namespace Readout

open Rotations
variable {p : ProbabilityMeasure Axis}

open Record
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)

theorem tensor (hp : Mixed.Uniform p) (f : X → Axis → ℂ)
    (hf : ∀ i, Continuous (f i)) (l : List X) (hl : l.Nodup) :
    quantize G o p (Factor.sequence f l) = (l.map fun i => read G o p i (f i)).prod := by
  let v := (Finset.univ \ l.toFinset).toList
  have hv (i : X) : i ∈ v ↔ i ∉ l := by simp [v]
  have hu : Finset.univ.toList.Perm (l ++ v) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      (hl.append (Finset.nodup_toList _) (List.disjoint_left.mpr ?_))).mpr ?_
    · intro i hi hi';exact (hv i).mp hi' hi
    · intro i;simp;exact Classical.em _
  let g (i : X) := if i ∈ l then f i else fun _ => (1:ℂ)
  have hgl (i : X) (hi : i ∈ l) : g i = f i := by simp [g,hi]
  have hgv (i : X) (hi : i ∈ v) : g i = fun _ => 1 := by simp [g,(hv i).mp hi]
  have hg (i : X) : Continuous (g i) := by unfold g;split;exact hf i;exact continuous_const

  have hx : Factor.sequence g (l ++ v) = Factor.sequence f l := by
    funext r
    unfold Factor.sequence
    rw [List.map_append,List.prod_append,List.prod_eq_one (l:=v.map fun i => g i (r i)) ?_,mul_one]
    · exact congrArg List.prod (List.map_congr_left (fun i hi => by rw [hgl i hi]))
    · intro a ha;obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha;rw [hgv i hi]
  rw [← hx,joint G o p g hg _ hu,List.map_append,List.prod_append,
    List.prod_eq_one (l:=v.map fun i => read G o p i (g i)) ?_,mul_one]
  · exact congrArg List.prod (List.map_congr_left (fun i hi => by rw [hgl i hi]))
  · intro a ha;obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha;rw [hgv i hi,neutral G o hp]

theorem normalized (hp : Mixed.Uniform p) : quantize G o p (fun _ => 1) = 1 :=
  tensor G o hp (fun _ _ => 1) (fun _ => continuous_const) [] (by simp)

theorem int_symbol (p : ProbabilityMeasure Axis) {f : Space X → ℂ} (hf : Continuous f) :
    Integrable (fun r => f r • sheet G o r) (base X p) :=
  (hf.smul (sheet_cont G o)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem quant_sub (p : ProbabilityMeasure Axis) {f g : Space X → ℂ} (hf : Continuous f)
    (hg : Continuous g) : quantize G o p (fun r => f r - g r) =
      quantize G o p f - quantize G o p g := by
  simp only [quantize,sub_smul]
  exact integral_sub (int_symbol G o p hf) (int_symbol G o p hg)

theorem quant_scale (p : ProbabilityMeasure Axis) (f : Space X → ℂ) (c : ℂ) :
    quantize G o p (fun r => c * f r) = c • quantize G o p f := by
  simp only [quantize,mul_smul,integral_smul]

theorem quant_star (p : ProbabilityMeasure Axis) {f : Space X → ℂ} (hf : Continuous f) :
    quantize G o p (fun r => conj (f r)) = (quantize G o p f)ᴴ := by
  let L : Operator X →L[ℝ] Operator X := (starL ℝ).toContinuousLinearMap
  refine Eq.trans ?_ (L.integral_comp_comm (int_symbol G o p hf))
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  change _ = (f r • sheet G o r)ᴴ
  rw [Matrix.conjTranspose_smul,(sheet_positive G o r).isHermitian.eq]
  rfl

end Readout
end Hubbard.Electron
