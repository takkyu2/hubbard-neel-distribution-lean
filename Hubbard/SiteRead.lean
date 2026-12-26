module

public import Hubbard.Averaged
public import Hubbard.Mixed
public import Hubbard.Factorization

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion
namespace Readout
abbrev Axis := XY.Square.Direction
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)




def nx (d : Axis) := d.val.1.re
def ny (d : Axis) := d.val.1.im
def nz (d : Axis) := d.val.2

theorem unit (d : Axis) : nx d ^ 2 + ny d ^ 2 + nz d ^ 2 = 1 := Rotations.on_sphere d

theorem direction (d : Axis) : Direction (nx d,ny d,nz d) := unit d

@[fun_prop] theorem cont_x : Continuous nx := by unfold nx;fun_prop
@[fun_prop] theorem cont_y : Continuous ny := by unfold ny;fun_prop
@[fun_prop] theorem cont_z : Continuous nz := by unfold nz;fun_prop

def spin (i : X) (d : Axis) :=
  (nx d:ℂ) • sx o i + (ny d:ℂ) • sy o i + (nz d:ℂ) • sz o i

def localOp (i : X) (d : Axis) := 1 + (2*(G.sign i:ℂ)) • spin o i d

@[fun_prop] theorem cont_spin (i : X) : Continuous (spin o i) := by unfold spin;fun_prop
@[fun_prop] theorem cont_local (i : X) : Continuous (localOp G o i) := by unfold localOp;fun_prop

theorem spin_gate (d : Axis) :
    ∃ U : Operator X, IsGate U ∧ (∀ i, act U (sz o i) = spin o i d) := by
  obtain ⟨θ,ϕ,hx,hy,hz⟩ := (direction d).polar
  refine ⟨_,rotateSpin_gate o θ ϕ,fun i => ?_⟩
  rw [rotateSpin_z,hx,hy,hz]
  rfl



theorem up (i : X) (s : Bool) : (n o i s).PosSemidef := by
  simpa only [n,bilinear,create,destroy,c_adj,Bool.not_true] using
    Matrix.posSemidef_self_mul_conjTranspose (c o (i,s) true)

theorem down (i : X) (s : Bool) : (1 - n o i s).PosSemidef := by
  have hz : 1 - n o i s = c o (i,s) false * c o (i,s) true :=
    (eq_sub_of_add_eq (show c o (i,s) false * c o (i,s) true + n o i s = 1 by
      simpa [n,bilinear,create,destroy] using car o (i,s) (i,s) false true)).symm
  rw [hz]
  simpa only [c_adj,Bool.not_false] using Matrix.posSemidef_self_mul_conjTranspose
    (c o (i,s) false)

theorem z_positive (i : X) : (1 + (2*(G.sign i:ℂ)) • sz o i).PosSemidef := by
  rcases mul_self_eq_one_iff.mp (G.unit i) with h|h
  · rw [h,sz]
    convert (up o i true).add (down o i false) using 1
    push_cast;module
  rw [h,sz]
  convert (up o i false).add (down o i true) using 1
  push_cast;module

theorem local_positive (i : X) (d : Axis) : (localOp G o i d).PosSemidef := by
  obtain ⟨U,hU,hz⟩ := spin_gate o d
  rw [localOp,← hz i,← act_smul,← hU.one,← act_add]
  exact (z_positive G o i).conjTranspose_mul_mul_same _



theorem spin_in (i : X) (d : Axis) : Support.In o {i} (spin o i d) := by
  have h (s t : Bool) := Support.bil o (S:={i}) (Finset.mem_singleton_self i)
    (Finset.mem_singleton_self i) s t
  have hx : Support.In o {i} (sx o i) := ((h true false).add (h false true)).scale _
  have hy : Support.In o {i} (sy o i) := ((h true false).sub (h false true)).scale _
  have hz : Support.In o {i} (sz o i) := ((h true true).sub (h false false)).scale _
  exact ((hx.scale _).add (hy.scale _)).add (hz.scale _)

theorem spin_comm {i j : X} (d e : Axis) (h : i ≠ j) :
    Commute (spin o i d) (spin o j e) := by
  have ht : j ∉ ({i} : Finset X) := by simpa using h.symm
  have hc (s t : Bool) := spin_in o i d j j s t ht ht
  have hx : Commute (spin o i d) (sx o j) := ((hc true false).add_right (hc false true)).smul_right _
  have hy : Commute (spin o i d) (sy o j) := ((hc true false).sub_right (hc false true)).smul_right _
  have hz : Commute (spin o i d) (sz o j) := ((hc true true).sub_right (hc false false)).smul_right _
  exact ((hx.smul_right _).add_right (hy.smul_right _)).add_right (hz.smul_right _)

theorem local_comm {i j : X} (d e : Axis) (h : i ≠ j) :
    Commute (localOp G o i d) (localOp G o j e) := by
  unfold localOp
  exact (Commute.one_left _).add_left ((Commute.one_right _).add_right
    (((spin_comm o d e h).smul_left _).smul_right _))


end Readout
end Hubbard.Electron
