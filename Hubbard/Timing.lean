module

public import Hubbard.Program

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
open Pieces Motion Script
namespace TimedInput
variable {D : Type} {X' : Type}
    {t u e T τ : ℝ} {n m : ℕ} {v : Input X D} {w : Script D}

def fixed (s : Span) (j : D) : Script D := [(s,j)]
def block (s : Span) (j : ℕ → D) (k l : ℕ) : Script D :=
  (List.range' k l).map fun i => (s,j i)

theorem duration_add (w q : Script D) : duration (w++q) = duration w + duration q := by
  simp [duration]

theorem expense_add (w q : Script D) :
    expense t u T (w++q) v = expense t u T w v + expense t u T q v := by
  simp [expense]

theorem view_add (G : Lattice X) (w q : Script D) :
    view G t u e (w++q) v = view G t u e w v * view G t u e q v := by
  simp [view]

theorem block_add (s : Span) (j : ℕ → D) (k l r : ℕ) :
    block s j k (l+r) = block s j k l ++ block s j (k+l) r := by
  rw [block,← List.range'_append_1,List.map_append]
  rfl

theorem duration_block (s : Span) (j : ℕ → D) (k l : ℕ) :
    duration (block s j k l) = l*s.val := by
  induction l generalizing k with
  | zero => simp [block,duration]
  | succ l ih =>
    rw [block_add,duration_add,ih]
    simp [block,duration,Nat.cast_succ,add_mul]

theorem expense_block (s : Span) (j : ℕ → D) (k l : ℕ) (a : Field X)
    (h : ∀ i, k ≤ i → i < k+l → v (j i) = a) :
    expense t u T (block s j k l) v = bill t u T a * (l*s.val) := by
  induction l with
  | zero => simp [block,expense]
  | succ l ih =>
    rw [block_add,expense_add,ih (fun i hi hi' => h i hi (by omega))]
    simp only [block,expense,List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,h (k+l) (by omega) (by omega),Nat.cast_succ]
    ring

theorem view_block (G : Lattice X) (s : Span) (j : ℕ → D) (k l : ℕ) (a : Field X)
    (h : ∀ i, k ≤ i → i < k+l → v (j i) = a) :
    view G t u e (block s j k l) v = Flow.U (tilt G t u e a) (l*s.val) := by
  induction l with
  | zero => simp [block,view,Flow.zero]
  | succ l ih =>
    rw [block_add,view_add,ih (fun i hi hi' => h i hi (by omega))]
    simp only [block,view,List.range'_succ,List.range'_zero,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,h (k+l) (by omega) (by omega),Nat.cast_succ,
      add_mul,one_mul,mul_one,Record.U_add]



theorem bill_one (t u T : ℝ) : bill t u T (1 : Field X) = 0 := by
  simp [bill,fee,weight,change,imag]

abbrev Port (m n : ℕ) := Option (Fin m ⊕ Fin (3*n+1))
def index (m n i : ℕ) : Port m n := some (.inr ⟨min i (3*n),by omega⟩)

def send (s : Schedule X m) (j : Fin (n+1)) (a : Field X) : Input X (Port m n)
  | none => 1
  | some (.inl i) => fun p => (s i p:ℂ)
  | some (.inr i) => if j.val ≤ i.val ∧ i.val < n+2*j.val then a else 1

variable (s : Schedule X m) (j : Fin (n+1)) (a : Field X)
omit [Fintype X] in
theorem send_index (i : ℕ) (hi : i ≤ 3*n) :
    send s j a (index m n i) = if j.val ≤ i ∧ i < n+2*j.val then a else 1 := by
  simp [send,index,min_eq_left hi]

omit [Fintype X] in
theorem send_pre (i : ℕ) (_ : 0 ≤ i) (hi : i < 0+j.val) :
    send s j a (index m n i) = 1 := by
  rw [send_index s j a i (by omega),ite_eq_right (by omega)]

omit [Fintype X] in
theorem send_on (i : ℕ) (h : j.val ≤ i) (hi : i < j.val+(n+j.val)) :
    send s j a (index m n i) = a := by
  rw [send_index s j a i (by omega),ite_eq_left (by omega)]

omit [Fintype X] in
theorem send_post (i : ℕ) (h : j.val+(n+j.val) ≤ i)
    (hi : i < (j.val+(n+j.val))+2*(n-j.val)) :
    send s j a (index m n i) = 1 := by
  rw [send_index s j a i (by omega),ite_eq_right (by omega)]

def grid (m n : ℕ) (δ : Span) := block δ (index m n) 0 (3*n)

theorem grid_split (m : ℕ) (δ : Span) (j : Fin (n+1)) :
    grid m n δ =
      block δ (index m n) 0 j.val ++ block δ (index m n) j.val (n+j.val) ++
        block δ (index m n) (j.val+(n+j.val)) (2*(n-j.val)) := by
  rw [grid,show 3*n = j.val+(n+j.val)+2*(n-j.val) by omega,block_add,block_add,
    zero_add,zero_add]

theorem expense_grid (δ : Span) :
    expense t u T (grid m n δ) (send s j a) = bill t u T a * ((n+j.val:ℝ)*δ.val) := by
  rw [grid_split m δ j,expense_add,expense_add,
    expense_block _ _ _ _ _ (send_pre s j a),
    expense_block _ _ _ _ _ (send_on s j a),
    expense_block _ _ _ _ _ (send_post s j a),bill_one]
  simp

theorem view_grid (G : Lattice X) (δ : Span) :
    view G t u e (grid m n δ) (send s j a) =
      Flow.U (-generator G t u e) (j.val*δ.val) *
      Flow.U (tilt G t u e a) ((n+j.val:ℝ)*δ.val) *
      Flow.U (-generator G t u e) (2*((n:ℝ)-j.val)*δ.val) := by
  rw [grid_split m δ j,view_add,view_add,view_block G _ _ _ _ _ (send_pre s j a),
    view_block G _ _ _ _ _ (send_on s j a),view_block G _ _ _ _ _ (send_post s j a),
    tilt_one,Nat.cast_mul,Nat.cast_sub (Nat.le_of_lt_succ j.isLt),Nat.cast_add,Nat.cast_ofNat]



def shots (m n : ℕ) (h : Span) : Script (Port m n) :=
  List.ofFn fun i : Fin m => (h,some (.inl i))

theorem duration_shots (m n : ℕ) (h : Span) : duration (shots m n h) = m*h.val := by
  simp [duration,shots,List.map_ofFn,Function.comp_def,List.ofFn_const]

theorem view_shots (G : Lattice X) (h : Span) :
    view G t u e (shots m n h) (send s j a) = action G t u e s h.val := by
  simp only [view,shots,List.map_ofFn,Function.comp_def,send,tilt_real,action,cell]

theorem expense_shots (h : Span) :
    expense t u T (shots m n h) (send s j a) =
      (∑ i, bill t u T (fun p => (s i p:ℂ)))*h.val := by
  simp only [expense,shots,List.map_ofFn,Function.comp_def,send,List.sum_ofFn,Finset.sum_mul]

omit [Fintype X] in
theorem pure_send (hs : ∀ i p, |s i p| = 1) (ha : ∀ p, ‖a p‖ = 1) :
    Pure (send s j a) := by
  rintro (_|i|i) p
  · simp [send]
  · simp [send,hs]
  simp only [send]
  split
  · exact ha p
  simp

omit [Fintype X] in
theorem bound_send {Y : Finset X} (hs : ∀ i p, p.1 ∉ Y → s i p = 1)
    (ha : ∀ p, p.1 ∉ Y → a p = 1) : Bound Y (send s j a) := by
  rintro (_|i|i) p hp
  · rfl
  · simp [send,hs _ _ hp]
  simp only [send]
  split
  · exact ha p hp
  rfl

omit [Fintype X] in
theorem mirror_send : mirror (send s j a) = send s j (fun p => conj (a p)) := by
  funext i p
  rcases i with (_|i|i) <;> simp [mirror,send]
  split <;> simp

end TimedInput
end Signal
end Record
end Hubbard.Electron
