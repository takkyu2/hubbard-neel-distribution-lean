module

public import Hubbard.GridTest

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
variable {u : ℝ → Vector} {D : Space X → ℝ} {N L K M : ℕ} {he : Even (L+3)}

theorem Aligned.dep (hf : Aligned G a Y H b ξ A f) : DependsOn f Y := by
  obtain ⟨I,F,v,z,hv,_,rfl⟩ := hf
  intro r s hr
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨hi,hj,_⟩ := Current.ends G (hv i).path
  have ha := sum_congr (s₁:=Y) (s₂:=Y) rfl fun k (h : k ∈ Y) =>
    congrArg (fun d => (v i).α k * axisValue a d) (hr k h)
  simp only [Packet.atAxis,hr _ hi,hr _ hj,ha]

theorem GridTest.dep (h : GridTest G u Y H N θ ξ A D) : DependsOn D Y := by
  obtain ⟨F,hf,e⟩ := h
  intro r s hr
  apply Complex.ofReal_injective
  rw [show (D r:ℂ) = _ from congrFun e r,show (D s:ℂ) = _ from congrFun e s,Trig.average,
    Trig.average]
  exact congrArg (· / (N:ℂ)) (sum_congr rfl fun i _ => (hf i).dep hr)

theorem GridTest.cont (h : GridTest G u Y H N θ ξ A D) : Continuous D := by
  obtain ⟨F,hf,e⟩ := h
  have hc : Continuous (Trig.average N F) := by
    unfold Trig.average
    exact (continuous_finsetSum _ fun i _ => (hf i).cont).div_const _
  rw [← e] at hc
  exact Complex.continuous_re.comp hc

theorem labels_restrict {ι : Type} [Fintype ι] (Z : ι → Finset X) (T : Finset ι) (p : X) :
    (Cube.labels (fun i : T => Z i) p).card ≤ (Cube.labels Z p).card := by
  apply card_le_card_of_injOn (fun i => i.val)
  · intro i hi
    exact (Cube.mem_labels Z p i.val).mpr ((Cube.mem_labels (fun j : T => Z j) p i).mp hi)
  exact Subtype.val_injective.injOn

theorem grid_subset {ι : Type} [Fintype ι] {Z : ι → Finset (Site L)}
    {F : ι → Space (Site L) → ℝ} (hn : 0 < N) (hu : ∀ t, Direction (u t))
    (hf : ∀ i, GridTest (squareBox he) u (Z i) H N
      (x^((-86:ℝ)/100)) (x^((109:ℝ)/100)) A (F i))
    (hc : ∀ p, (Cube.labels Z p).card ≤ K) (hm : ∀ i, (Z i).card ≤ M) (T : Finset ι) :
    Averaged he T.card H M K A x (fun r => (↑(∑ i ∈ T, F i r):ℂ)) := by
  choose W hw heq using hf
  let P := fun n (r : Space (Site L)) => ∑ i : T, W i n r
  have ht (n : ℕ) : Tests he T.card H M K A x (P n) :=
    ⟨T,inferInstance,u (node N n),fun i => Z i,fun i => W i n,Fintype.card_coe _,
      hu _,fun i => hw i n,fun p => (labels_restrict Z T p).trans (hc p),fun i => hm i,rfl⟩
  have e (r : Space (Site L)) :
      (↑(∑ i ∈ T, F i r):ℂ) = Trig.average N P r := by
    rw [← sum_attach T (fun i => F i r),Complex.ofReal_sum]
    change (∑ i : T, (F i r:ℂ)) = _
    simp_rw [show ∀ i, (F i r:ℂ) = Trig.average N (W i) r from fun i => congrFun (heq i) r]
    simp only [Trig.average,P,← sum_div]
    rw [sum_comm]
  rw [show (fun r => (↑(∑ i ∈ T, F i r):ℂ)) = _ from funext e]
  exact tests_grid hn ht

end Readout
end Hubbard.Electron
