module

public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory ProbabilityTheory
namespace Hubbard
namespace Factor
variable {Ω A X : Type} [NormedRing A]

abbrev law (X : Type) [Fintype X] [MeasurableSpace Ω] (μ : Measure Ω) :=
  Measure.pi (fun _ : X => μ)



def sequence (g : X → Ω → A) (l : List X) (r : X → Ω) :=
  (l.map fun i => g i (r i)).prod

theorem continuous_sequence [TopologicalSpace Ω] {g : X → Ω → A} (hg : ∀ i, Continuous (g i)) (l : List X) :
    Continuous (sequence g l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih => exact ((hg i).comp (continuous_apply i)).mul ih

theorem sequence_equal (g : X → Ω → A) (l : List X) {r t : X → Ω}
    (h : ∀ j ∈ l, r j = t j) : sequence g l r = sequence g l t := by
  unfold sequence
  exact congrArg List.prod (List.map_congr_left fun j hj => congrArg (g j) (h j hj))

variable [Inhabited Ω]

def fill (s : Finset X) (r : s → Ω) (j : X) : Ω :=
  if h : j ∈ s then r ⟨j,h⟩ else default

theorem continuous_fill [TopologicalSpace Ω] (s : Finset X) : Continuous (fill (Ω:=Ω) s) := by
  refine continuous_pi fun j => ?_
  by_cases h : j ∈ s
  · simpa [fill,h] using (continuous_apply (A:=fun _ : s => Ω) ⟨j,h⟩)
  · simp [fill,h]; exact continuous_const

variable [Fintype X] [TopologicalSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [MeasurableSpace A] [BorelSpace A] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem independent {g : X → Ω → A} (hg : ∀ i, Continuous (g i))
    (l : List X) (i : X) (hi : i ∉ l) :
    IndepFun (fun r : X → Ω => g i (r i)) (sequence g l) (law X μ) := by
  let s := l.toFinset
  have he : iIndepFun (fun (j : X) (r : X → Ω) => r j) (law X μ) :=
    iIndepFun_pi (X:=fun _ : X => id) (μ:=fun _ => μ) (fun _ => aemeasurable_id)
  have hd : Disjoint ({i} : Finset X) s := by simpa [s] using hi
  have hb := he.indepFun_finset _ _ hd (fun j => measurable_pi_apply j)
  have hx := hb.comp ((hg i).comp (continuous_apply (A:=fun _ : ({i} : Finset X) => Ω)
    (⟨i,Finset.mem_singleton_self i⟩ : ↥({i} : Finset X)))).measurable
    (((continuous_sequence hg l).comp (continuous_fill s)).measurable)
  have hq : (fun r : X → Ω => sequence g l (fill s (fun j => r j))) = sequence g l := by
    funext r
    exact sequence_equal _ _ fun j hj => by simp [fill,s,hj]
  rw [← hq]
  exact hx



variable [NormedAlgebra ℝ A] [CompleteSpace A] [CompactSpace Ω]

theorem expected {g : X → Ω → A} (hg : ∀ i, Continuous (g i))
    (l : List X) (hl : l.Nodup) :
    (∫ r, sequence g l r ∂law X μ) = (l.map fun i => ∫ x, g i x ∂μ).prod := by
  induction l with
  | nil => simp [sequence]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have he := independent (μ:=μ) hg l i hi
    have hu : Continuous (fun r : X → Ω => g i (r i)) :=
      (hg i).comp (continuous_apply i)
    have hm := he.integral_bilin
      (hu.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_sequence hg l).integrable_of_hasCompactSupport (.of_compactSpace _))
      (ContinuousLinearMap.mul ℝ A)
    have hs := measurePreserving_eval (fun _ : X => μ) i
    have hq : (∫ r : X → Ω, g i (r i) ∂law X μ) = ∫ x, g i x ∂μ := by
      calc
        _ = ∫ x, g i x ∂Measure.map (Function.eval i) (law X μ) :=
          (integral_map hs.measurable.aemeasurable (hg i).aestronglyMeasurable).symm
        _ = _ := by rw [hs.map_eq]
    rw [hq,ih hl] at hm
    exact hm

end Factor
end Hubbard
