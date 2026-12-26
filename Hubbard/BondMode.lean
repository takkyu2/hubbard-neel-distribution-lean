module

public import Hubbard.FirstDefect
public import Hubbard.Sparse

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}

def both (j k : X) : Operator X := bad j * bad k
def failure (j k : X) : Operator X := 1 - active j k

def pairR (a : ℝ) (j k : X) := both j k - a • make o j k

def unperturbed (j k : X) := (make o j k)ᴴ * make o j k

def Aligned (B : Operator X) := ∀ j, Commute (bad j) B

theorem both_adj (j k : X) : (both j k)ᴴ = both j k := by
  rw [both,Matrix.conjTranspose_mul,bad_adj,bad_adj,(bad_comm k j).eq]

theorem both_make (h : j ≠ k) : both j k * make o j k = make o j k := by
  rw [both,mul_assoc,make_swap o j k,born_pair o h.symm,make_swap o k j,born_pair o h]

theorem rear (h : j ≠ k) : (make o j k)ᴴ * both j k = (make o j k)ᴴ := by
  rw [← both_adj j k,← Matrix.conjTranspose_mul,both_make o h]

theorem Aligned.joint (h : Aligned B) (j k : X) : Commute (both j k) B :=
  (h j).mul_left (h k)

theorem Aligned.omitPair (h : Aligned B) (j k : X) : Commute (failure j k) B :=
  (Commute.one_left _).sub_left (((Commute.one_left B).sub_left (h j)).mul_left
    ((Commute.one_left B).sub_left (h k)))

theorem rest_part (h : Aligned B) (hd : j ≠ k) :
    bracket (rest o j k) B =
      failure j k * bracket (Exchange.transfer o j k) B * failure j k := by
  have hc := (h.omitPair j k).eq
  rw [rest_eq o hd,bracket,bracket]
  change failure j k * _ * failure j k * B - B * (failure j k * _ * failure j k) = _
  rw [mul_assoc _ (failure j k),hc,← mul_assoc B,← mul_assoc B,← hc]
  simp only [mul_sub,sub_mul,mul_assoc]
  rw [hc]

theorem brackets_pair (h : Aligned B) (hd : j ≠ k) :
    both j k * bracket (make o j k) B = bracket (make o j k) B ∧
    bracket (make o j k)ᴴ B * both j k = bracket (make o j k)ᴴ B := by
  have hc := (h.joint j k).eq
  constructor
  · rw [bracket,mul_sub,← mul_assoc,both_make o hd,← mul_assoc,hc,mul_assoc,both_make o hd]
  rw [bracket,sub_mul,mul_assoc,← hc,← mul_assoc,rear o hd,mul_assoc B,rear o hd]

theorem bond_reduction (h : Aligned B) (hd : j ≠ k) (a : ℝ) :
    bracket (Exchange.transfer o j k) B - a • bracket (unperturbed o j k) B =
    (pairR o a j k)ᴴ * bracket (make o j k) B +
    bracket (make o j k)ᴴ B * pairR o a j k +
    failure j k * bracket (Exchange.transfer o j k) B * failure j k := by
  have hh : bracket (unperturbed o j k) B = (make o j k)ᴴ * bracket (make o j k) B +
      bracket (make o j k)ᴴ B * make o j k := by
    simp only [bracket,unperturbed,mul_sub,sub_mul,mul_assoc]
    abel
  have hr : bracket (Exchange.transfer o j k) B = bracket (rest o j k) B +
      (bracket (make o j k) B + bracket (make o j k)ᴴ B) := by
    rw [rest,excite,Current.left_sub,Current.left_add,sub_add_cancel]
  obtain ⟨hf,hg⟩ := brackets_pair o h hd
  rw [pairR,Matrix.conjTranspose_sub,both_adj,Matrix.conjTranspose_smul,star_trivial,
    sub_mul,mul_sub,hf,hg,Matrix.smul_mul,Matrix.mul_smul,hh,smul_add,← rest_part o h hd,hr]
  abel

end Charge
end Hubbard.Electron
