module

public import Hubbard.Exposure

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

namespace Signal
open Support Exchange Flip Pieces
variable {S J : Type} [CommGroup S] (F : J → Bank S) {L : ℕ} (he : Even (L+3))
    (Y : Finset (Site L)) (d m : ℕ)

open Circuit
variable [Fintype S] (t u e : ℝ)

variable (w : List (Frame (Site L) S))
open Motion

def neutralStep := ((-(length w / 2 : ℝ) : ℂ),
  base t u e he (fun _ : S => (1 : Field (Site L))))

def series :=
  w.map (normal he Y d t u e) ++ [neutralStep he t u e w]

variable {F he Y d t u e w}

omit [Fintype S] in
theorem series_valid (hw : spread F w) : valid F he Y d t u e (series he Y d t u e w) := by
  apply hw.valid.append
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  refine ⟨fun _ => 1,⟨fun _ _ => norm_one,fun _ => ?_,fun _ _ _ _ _ => rfl⟩,rfl⟩
  exact ⟨∅,by simp,fun _ _ _ _ => rfl⟩

omit [Fintype S] in
theorem series_time :
    clock (series he Y d t u e w) = length w + length w/2 := by
  rw [series,clock_append,normal_clock]
  have hp := length_nonneg w
  simp [Circuit.clock,neutralStep,abs_of_nonneg hp]

theorem neutral_value (s : S) :
    process [neutralStep he t u e w] s = exp (half (squareBox he) t u e w) := by
  simp only [process,neutralStep,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    U_point,base,tilt_one,half]
  rw [U,← Complex.ofReal_neg,Complex.coe_smul,neg_smul,smul_neg,neg_neg]

theorem neutral_back (s : S) :
    rewind [neutralStep he t u e w] s = exp (-(half (squareBox he) t u e w)) := by
  simp only [rewind,neutralStep,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.prod_cons,List.prod_nil,mul_one,U_point,base,tilt_one,half]
  rw [U,neg_neg,Complex.coe_smul,smul_neg]

theorem neutral_push (s : S) (V : Operator (Site L)) :
    push [neutralStep he t u e w] (fixed S V) s = chargeAt (half (squareBox he) t u e w) V := by
  rw [push_eq,Pi.mul_apply,Pi.mul_apply,neutral_value,neutral_back]
  rfl

theorem series_eq {s : S} (hs : quiet Y d w s) (V : Operator (Site L)) :
    push (series he Y d t u e w) (fixed S V) s * run (squareBox he) t u e w s =
      run (squareBox he) t u e w s * chargeAt (half (squareBox he) t u e w) V := by
  rw [series,push_append,push_eq,← normal_eq hs,← Pi.mul_apply,mul_assoc,rewind_process,
    mul_one,Pi.mul_apply,neutral_push]


omit [Fintype S] in
theorem run_inverse :
    run (squareBox he) t u e w 1 * exp (length w • generator (squareBox he) t u e) = 1 := by
  rw [run_first,Flow.U,smul_neg,Pressure.cancel_neg]

theorem ratio_first {k : S} (hk : inside Y w k) :
    ratio he Y d t u e k w 1 =
      run (squareBox he) t u e w k * exp (length w • generator (squareBox he) t u e) := by
  have hh := ratio_eq (t:=t) (u:=u) (e:=e) (he:=he) (d:=d) quiet_one hk
  rw [mul_one] at hh
  rw [← hh,mul_assoc,run_inverse,mul_one]

theorem series_first (V : Operator (Site L)) :
    push (series he Y d t u e w) (fixed S V) 1 =
      exp (-(half (squareBox he) t u e w)) * V * exp (half (squareBox he) t u e w) := by
  let +nondep : NormedAlgebra ℚ (Op (Mode (Site L))) := .restrictScalars ℚ ℝ _
  let G := generator (squareBox he) t u e
  let H := half (squareBox he) t u e w
  have heq : length w • G = H+H := by
    unfold H half G
    rw [← add_smul,add_halves]
  have hh := series_eq (Y:=Y) (d:=d) (he:=he) (t:=t) (u:=u) (e:=e) (w:=w) quiet_one V
  have h1 : run (squareBox he) t u e w 1 = exp (-H)*exp (-H) := by
    rw [run_first,Flow.U,smul_neg,heq,neg_add,← exp_add_of_commute (Commute.refl _)]
  have hi := congrArg (fun x => x * exp (length w • G)) hh
  rw [mul_assoc,run_inverse,h1,chargeAt,heq,mul_one,exp_add_of_commute (Commute.refl H)] at hi
  rw [hi]
  change exp (-H) * exp (-H) * (exp H * V * exp (-H)) * (exp H * exp H) = _
  simp only [← mul_assoc]
  rw [mul_assoc (exp (-H)) (exp (-H)),Pressure.cancel_neg,mul_one,
    mul_assoc (exp (-H)*V) (exp (-H)),Pressure.cancel_neg,mul_one]

end Signal
end Record
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Signal
open Flip
variable {S J : Type} [CommGroup S] {L : ℕ}
    {F : J → Bank S} {Y : J → Finset X} {w : List (Frame X S)}

def Home (F : J → Bank S) (Y : J → Finset X) (w : List (Frame X S)) :=
  ∀ j l, inside (Y j) w ((F j).k l)

omit [Fintype X] in
theorem Home.spread (h : Home F Y w) (hd : Pairwise fun i j => Disjoint (Y i) (Y j)) :
    Signal.spread F w := by
  intro f hf x
  by_cases hx : ∃ j, x ∈ Y j
  · obtain ⟨j,hj⟩ := hx
    refine ⟨{j},by simp,?_⟩
    intro i hi l s
    have hix : x ∉ Y i := fun hu =>
      Finset.disjoint_left.mp (hd (fun eq => hi (Finset.mem_singleton.mpr eq))) hu hj
    funext a
    simp only [map_mul,h i l f hf x hix a,one_mul]
  refine ⟨∅,by simp,?_⟩
  intro i _ l s
  funext a
  simp only [map_mul,h i l f hf x (fun hi => hx ⟨i,hi⟩) a,one_mul]

def Apart (Y : J → Finset (Site L)) (d : ℕ) :=
  Pairwise fun i j => Disjoint (Y i) (Halo.grow (Y j) d)

variable {Z : J → Finset (Site L)} {d : ℕ} {u : List (Frame (Site L) S)}

theorem Apart.disjoint (h : Apart Z d) : Pairwise fun i j => Disjoint (Z i) (Z j) :=
  fun _ _ hij => (h hij).mono_right (Halo.self _ _)

theorem Home.separate (h : Home F Z u) (hd : Apart Z d) :
    Bank.Separate F (fun j => quiet (Z j) d u) := by
  intro i j hij l s
  have hg (f) (hf : f ∈ u) (x) (hx : x ∈ Halo.grow (Z j) d) (a : Bool) :
      (f.2 (x,a)).val ((F i).k l*s) = (f.2 (x,a)).val s := by
    have hn : x ∉ Z i := fun hi => Finset.disjoint_left.mp (hd hij) hi hx
    simp only [map_mul,h i l f hf x hn a,one_mul]
  exact ⟨fun hs f hf x hx a => (hg f hf x hx a).symm.trans (hs f hf x hx a),
    fun hs f hf x hx a => (hg f hf x hx a).trans (hs f hf x hx a)⟩

end Signal
end Record
end Hubbard.Electron
