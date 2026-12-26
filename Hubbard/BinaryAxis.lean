module

public import Hubbard.LocalSpinBound
public import Hubbard.SignedRead

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)
    {i j k : X} {p : ProbabilityMeasure Axis} {A : Operator X}

theorem turn_charge (i j : X) (s : Bool) : Commute (bad i) (turn o j s) := by
  by_cases h : i = j
  · subst j
    have hc : Commute (good i) (turn o i s) :=
      (turn_on o i s).1.trans (turn_on o i s).2.symm
    have hu := (Commute.one_left _).sub_left hc
    rwa [good,sub_sub_cancel] at hu
  exact bad_bil_away o h h s (!s)

theorem rotate_charge (i : X) (θ ϕ : ℝ) :
    Commute (bad i) (rotateSpin o θ ϕ) := by
  have hp : Commute (bad i) (TotalPlus o) :=
    Commute.sum_right _ _ _ fun j _ => turn_charge o i j true
  have hm : Commute (bad i) (TotalMinus o) :=
    Commute.sum_right _ _ _ fun j _ => turn_charge o i j false
  exact ((((hp.sub_right hm).smul_right (1/2:ℂ)).smul_right θ).exp_right).mul_right
    (((((bad_N o i true).sub_right (bad_N o i false)).smul_right
      (Complex.I/2)).smul_right ϕ).exp_right)

theorem charge_spin (i j : X) (d : Axis) : Commute (bad i) (spin o j d) := by
  have he : Commute (bad i) (sx o j) :=
    ((turn_charge o i j true).add_right (turn_charge o i j false)).smul_right _
  have hf : Commute (bad i) (sy o j) :=
    ((turn_charge o i j true).sub_right (turn_charge o i j false)).smul_right _
  have hg : Commute (bad i) (sz o j) :=
    ((bad_n o i j true).sub_right (bad_n o i j false)).smul_right _
  exact ((he.smul_right _).add_right (hf.smul_right _)).add_right (hg.smul_right _)

def negative (i : X) (d : Axis) :=
  (1/2:ℂ) • (good i - (2*(G.sign i:ℂ)) • spin o i d)

def axisP (i : X) (d : Axis) (s : Bool) : Operator X :=
  if s then 1 - negative G o i d else negative G o i d

theorem negative_z (i : X) : ∃ s, (1/2:ℂ) • (good i - (2*(G.sign i:ℂ)) • sz o i) =
    single o i s := by
  rcases mul_self_eq_one_iff.mp (G.unit i) with h|h
  · refine ⟨false,?_⟩
    rw [h,good,bad_eq o,sz,single]
    simp only [Bool.not_false,Complex.ofReal_one,mul_sub,mul_one,n_commute o i i false true]
    module
  refine ⟨true,?_⟩
  rw [h,good,bad_eq o,sz,single]
  simp only [Bool.not_true,Complex.ofReal_neg,Complex.ofReal_one,mul_sub,mul_one]
  module

theorem negative_form (i : X) (d : Axis) :
    ∃ s U, IsGate U ∧ Commute (N o true + N o false) U ∧
      negative G o i d = act U (single o i s) := by
  obtain ⟨θ,ϕ,hx,hy,hz⟩ := (direction d).polar
  obtain ⟨s,hs⟩ := negative_z G o i
  have hg := rotateSpin_gate o θ ϕ
  refine ⟨s,_,hg,Canonical.rotate_total o θ ϕ,?_⟩
  rw [← hs,act_smul,act_sub,act_smul,rotateSpin_z,hx,hy,hz,
    hg.fixed (A:=good i) ((Commute.one_left _).sub_left (rotate_charge o i θ ϕ))]
  rfl

theorem negative_properties (i : X) (d : Axis) :
    let A := negative G o i d
    Aᴴ = A ∧ A*A = A ∧ Commute A (N o true + N o false) := by
  obtain ⟨s,U,hg,hn,he⟩ := negative_form G o i d
  have hc (s t : Bool) : Commute (n o i s) (N o t) :=
    Commute.sum_right _ _ _ fun j _ => n_commute o i j s t
  have hs (s) := (hc s true).add_right (hc s false)
  have hh : Commute (single o i s) (N o true + N o false) :=
    (hs _).mul_left ((Commute.one_left _).sub_left (hs _))
  rw [he]
  refine ⟨?_,?_,?_⟩
  · rw [← act_adj,proj_self]
  · rw [← hg.act_mul,proj_table,ite_eq_left rfl]
  have h := congrArg (act U) hh.eq
  rwa [hg.act_mul,hg.act_mul,hg.fixed hn] at h

theorem axisP_adj (i : X) (d : Axis) (s : Bool) :
    (axisP G o i d s)ᴴ = axisP G o i d s := by
  unfold axisP
  split <;> simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    (negative_properties G o i d).1]

theorem axisP_table (i : X) (d : Axis) (s t : Bool) :
    axisP G o i d s * axisP G o i d t =
      if s = t then axisP G o i d s else 0 := by
  cases s <;> cases t <;> simp [axisP,mul_sub,sub_mul,(negative_properties G o i d).2.1]

theorem axisP_N (i : X) (d : Axis) (s : Bool) :
    Commute (axisP G o i d s) (N o true + N o false) := by
  have h := (negative_properties G o i d).2.2
  cases s
  · exact h
  exact (Commute.one_left _).sub_left h

theorem axisP_sum (i : X) (d : Axis) : axisP G o i d true + axisP G o i d false = 1 := by
  simp [axisP]

theorem axisP_opposite (i : X) (d : Axis) :
    axisP G o i d true + axisP G o i (opposite d) false = localOp G o i d := by
  simp only [axisP,Bool.false_eq_true,ite_false,ite_true,negative,localOp,antipodal]
  module

@[fun_prop] theorem axisP_cont (i : X) (s : Bool) :
    Continuous (fun d => axisP G o i d s) := by
  cases s <;> simp only [axisP,negative,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop

theorem axisP_comm (i : X) (d : Axis) (s : Bool)
    (hb : Commute A (bad i)) (hs : Commute A (spin o i d)) :
    Commute A (axisP G o i d s) := by
  have h : Commute A (negative G o i d) :=
    (((Commute.one_right _).sub_right hb).sub_right (hs.smul_right _)).smul_right _
  cases s
  · exact h
  exact (Commute.one_right _).sub_right h

theorem axisP_charge (i j : X) (d : Axis) (s : Bool) :
    Commute (bad j) (axisP G o i d s) :=
  axisP_comm G o i d s (bad_comm ..) (charge_spin ..)

theorem axisP_pair (h : i ≠ j) (d e : Axis) (s t : Bool) :
    Commute (axisP G o i d s) (axisP G o j e t) :=
  axisP_comm G o j e t (axisP_charge ..).symm
    (axisP_comm G o i d s (charge_spin ..).symm (spin_comm o _ _ h.symm)).symm

theorem axisP_away (hi : k ≠ i) (hj : k ≠ j) (d : Axis) (s : Bool) :
    Commute (transfer o i j) (axisP G o k d s) := by
  have hu : i ∉ ({k} : Finset X) := by simp [Ne.symm hi]
  have hv : j ∉ ({k} : Finset X) := by simp [Ne.symm hj]
  exact axisP_comm G o k d s (away o hi hj).symm (Commute.sum_left _ _ _
    fun r _ => ((spin_in o k d i j r r hu hv).add_right
      (spin_in o k d j i r r hv hu)).symm)

end Readout
end Hubbard.Electron
