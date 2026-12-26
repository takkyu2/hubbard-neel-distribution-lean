module

public import Hubbard.Cells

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

namespace Cube
open Circuit
variable {m : ℕ}
variable (G : Lattice X) (t u e τ : ℝ)

def tape (k : Signs X m) : List (Family (m:=m) X × Family (m:=m) X) :=
  List.ofFn fun l => (kernel t u e (fun s => schedule (k*s) l) G,
    kernel t u e (fun s => schedule s l) G)

def ratio (k : Signs X m) : Family (m:=m) X :=
  advance (tape G t u e k) τ 1

def charge (a : ℕ) (Q : Operator X) :=
  Motion.U (generator G t u e) (a*(τ:ℂ)) * Q * Motion.U (generator G t u e) (-(a*(τ:ℂ)))

def reverseClock (m : ℕ) : Family (m:=m) X := fun _ => generator G t u e

def insertTape (m a : ℕ) :=
  tape G t u e (1 : Signs X m) ++
    List.replicate a (reverseClock G t u e m,reverseClock G t u e m)

def placed (m a : ℕ) (Q : Operator X) : Family (m:=m) X :=
  advance (insertTape G t u e m a) τ (fun _ => Q)

theorem tape_length (k : Signs X m) : (tape G t u e k).length = m := List.length_ofFn

theorem insert_length (m a : ℕ) : (insertTape G t u e m a).length = m+a := by
  simp [insertTape,tape_length]

theorem left_clock (k s : Signs X m) : line (tape G t u e k) τ s = table G t u e τ (k*s) := by
  simp only [line,tape,point_prod,List.map_ofFn,Function.comp_def,U_point,
    kernel,table,action,cell]
  simp only [Motion.U,Flow.U,Complex.coe_smul]

theorem right_clock (k : Signs X m) :
    ((tape G t u e k).map fun p => Motion.U p.2 τ).prod = table G t u e τ := by
  funext s
  simp only [tape,point_prod,List.map_ofFn,Function.comp_def,U_point,
    kernel,table,action,cell]
  simp only [Motion.U,Flow.U,Complex.coe_smul]

theorem ratio_eq (k s : Signs X m) :
    ratio G t u e τ k s * table G t u e τ s = table G t u e τ (k*s) := by
  have hh := place (tape G t u e k) τ 1
  rw [right_clock,mul_one] at hh
  exact (congrFun hh s).trans (left_clock ..)

theorem placed_eq (a : ℕ) (Q : Operator X) (s : Signs X m) :
    placed G t u e τ m a Q s * table G t u e τ s = table G t u e τ s * charge G t u e τ a Q := by
  unfold placed insertTape
  rw [Circuit.split]
  let Y := advance (List.replicate a (reverseClock G t u e m,reverseClock G t u e m)) τ
    (fun _ => Q)
  have hh := place (tape G t u e (1 : Signs X m)) τ Y
  rw [right_clock] at hh
  refine (congrFun hh s).trans ?_
  rw [Pi.mul_apply,left_clock,one_mul]
  simp only [Y,advance_constant,Pi.mul_apply,U_point,reverseClock,charge]

variable {L : ℕ} (he : Even (L+3)) (Y : Finset (Site L))

def words (m : ℕ) :=
  {A : Family (m:=m) (Site L) →L[ℂ] Family (m:=m) (Site L) |
    Circuit.Step (Level he Y) A (size_rate Y t u)}

def Local (Y : Finset X) (k : Signs X m) : Prop := ∀ i ∉ Y, ∀ a l, k l (i,a) = 1

omit [Fintype X] in
theorem local_trivial (Y : Finset X) (m : ℕ) : Local Y (1 : Signs X m) :=
  fun _ _ _ _ => rfl

omit [Fintype X] in
theorem local_lift {Y : Finset X} {F : Test X m} (h : F.Local (↑Y : Set X)) (i : F.I) :
    Local Y (lift (F.mask i)) := by
  intro j hj a l
  simp [lift,(h i l (j,a)).2 hj]

theorem tape_ok {k : Signs (Site L) m} (h : Local Y k) :
    Admissible (words t u he Y m)
      ((tape (squareBox he) t u e k).map fun p => Circuit.pair p.1 p.2) := by
  intro A hA
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hA
  obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hp
  exact pair_step he t u e (read_mode l k) (bare l) (same_out h l)

theorem backwards (m : ℕ) :
    Circuit.pair (reverseClock (squareBox he) t u e m)
      (reverseClock (squareBox he) t u e m) ∈ words t u he Y m := by
  let A := reverseClock (squareBox he) t u e m
  have hq : kernel t u e (fun _ : Signs (Site L) m => 1) (squareBox he) = -A := by
    funext s
    exact drive_one ..
  have hr : Circuit.pair A A = - Circuit.pair (-A) (-A) := by
    ext f : 1
    rw [neg_apply,pair_apply,pair_apply,neg_mul,mul_neg]
    abel
  change Circuit.Step (Level he Y) (Circuit.pair A A) (size_rate Y t u)
  rw [hr,← hq]
  exact Circuit.Step.neg (pair_step he t u e plain plain (fun _ _ _ _ => rfl))

theorem insert_ok (m a : ℕ) :
    Admissible (words t u he Y m)
      ((insertTape (squareBox he) t u e m a).map fun p => Circuit.pair p.1 p.2) := by
  intro A hA
  rw [insertTape,List.map_append] at hA
  rcases List.mem_append.mp hA with h|h
  · exact tape_ok t u e he Y (local_trivial _ _) _ h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  rw [(List.mem_replicate.mp hp).2]
  exact backwards t u e he Y m

/-- Control by local tests. A test that grows no faster than 8^n on a
region enlarged by n steps can be used at the indicated price. -/
def Tested (A : Family (m:=m) (Site L)) (q : ℝ) : Prop :=
  ∀ (φ : Family (m:=m) (Site L) →L[ℂ] Operator (Site L)) (b : ℝ), 0 ≤ b →
    Detection (Level he Y) φ b 8 → ‖φ A‖ ≤ b*q

theorem advance_test (P : List (Family (m:=m) (Site L) × Family (m:=m) (Site L)))
    (hp : Admissible (words t u he Y m) (P.map fun p => Circuit.pair p.1 p.2))
    {A} (ha : Level he Y 0 A) (hs : P.length*|τ| * (8*size_rate Y t u) ≤ 1/2) :
    Tested he Y (advance P τ A) (2*‖A‖) := by
  intro φ b hb hφ
  have hk := size_rate_nonneg t u Y
  have hh := hφ.growth hb (by norm_num) (𝒮:=words t u he Y m)
    (K:=size_rate Y t u) (fun _ h => h) hk ha
  have he' := hh.bound hp (by positivity) (z:=(τ:ℂ))
    (by simpa only [List.length_map,Complex.norm_real,Real.norm_eq_abs] using hs)
  exact he'.trans_eq (by ring)

theorem ratio_test {k : Signs (Site L) m} (hk : Local Y k)
    (hs : m*|τ| * (8*size_rate Y t u) ≤ 1/2) :
    Tested he Y (ratio (squareBox he) t u e τ k) 2 := by
  have h1 : ‖(1 : Family (m:=m) (Site L))‖ = 1 := by
    change ‖fun _ : Signs (Site L) m => (1 : Operator (Site L))‖ = _
    rw [pi_norm_const,norm_one]
  intro φ b hb hp
  unfold ratio
  refine (advance_test (m:=m) (A:=1) t u τ he Y (tape (squareBox he) t u e k)
    (tape_ok t u e he Y hk) (level_one (m:=m) he Y) (by rw [tape_length]; exact hs) φ b hb hp).trans_eq ?_
  rw [h1,mul_one]

theorem placed_test (a : ℕ) {Q : Operator (Site L)}
    (hq : Support.In (spinOrder _) Y (act (shiba (squareBox he) (spinOrder _)) Q))
    (hs : ((m+a:ℕ):ℝ)*|τ| * (8*size_rate Y t u) ≤ 1/2) :
    Tested he Y (placed (squareBox he) t u e τ m a Q) (2*‖Q‖) := by
  intro φ b hb hp
  unfold placed
  refine (advance_test (m:=m) (A:=fun _ => Q) t u τ he Y
    (insertTape (squareBox he) t u e m a) (insert_ok t u e he Y m a)
    (level_const (m:=m) he hq) (by rw [insert_length]; exact hs) φ b hb hp).trans_eq ?_
  rw [pi_norm_const]

end Cube
end Record
end Hubbard.Electron
