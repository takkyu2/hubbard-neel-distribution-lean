module

public import Hubbard.Mobile

@[expose] public section
noncomputable section
open Classical Filter Topology
namespace Hubbard.Digit
open Complex

abbrev Grid (n : ℕ) := ↥(rootsOfUnity (n+1) ℂ)
def point {n : ℕ} (x : Grid n) : ℂ := x.val.val

def frac (x : ℂ) := x.arg / (2*Real.pi) + 1
def near (n : ℕ) (x : ℂ) : ℝ := ↑⌊frac x * ((n+1:ℕ):ℝ)⌋₊ / ((n+1:ℕ):ℝ)
def wave (s : ℝ) := exp (s * (2*Real.pi*I))

theorem wave_pow (n : ℕ) (x : ℂ) : wave (near n x) ^ (n+1) = 1 := by
  rw [wave,← exp_nat_mul,exp_eq_one_iff]
  refine ⟨(⌊frac x * ((n+1:ℕ):ℝ)⌋₊:ℤ),?_⟩
  rw [near,ofReal_div,ofReal_natCast,ofReal_natCast,← mul_assoc,mul_div_cancel₀ _ (show (↑(n+1:ℕ):ℂ) ≠ 0 by
    exact_mod_cast Nat.succ_ne_zero n)]
  simp

theorem wave_frac {x : ℂ} (hx : ‖x‖ = 1) : wave (frac x) = x := by
  have he := norm_mul_exp_arg_mul_I x
  rw [hx,ofReal_one,one_mul] at he
  rw [wave,frac,ofReal_add,ofReal_one,add_mul,one_mul,exp_periodic,ofReal_div,
    ofReal_mul,ofReal_ofNat,← mul_assoc,div_mul_cancel₀ _ (by
      exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))]
  exact he



def code (n : ℕ) (x : ℂ) : Grid n :=
  if x = 1 then 1 else rootsOfUnity.mkOfPowEq _ (wave_pow n x)

@[simp] theorem point_one (n : ℕ) : point (n:=n) 1 = 1 := rfl
@[simp] theorem code_one (n : ℕ) : code n 1 = 1 := by simp [code]

theorem point_norm {n : ℕ} (x : Grid n) : ‖point x‖ = 1 :=
  norm_eq_one_of_pow_eq_one ((mem_rootsOfUnity' ..).mp x.prop) (Nat.succ_ne_zero n)

theorem limit {x : ℂ} (hx : ‖x‖ = 1) :
    Tendsto (fun n => point (code n x)) atTop (𝓝 x) := by
  by_cases h : x = 1
  · simp [h]
  have ha : 0 ≤ frac x := by
    rw [frac,← neg_le_iff_add_nonneg,le_div_iff₀ (by positivity : 0 < 2*Real.pi)]
    linarith [neg_pi_lt_arg x,Real.pi_pos]
  have ht : Tendsto (fun n => near n x) atTop (𝓝 (frac x)) :=
    (tendsto_nat_floor_mul_div_atTop ha).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hw : Continuous wave := Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul (continuous_const (y:=2*Real.pi*I)))
  have hl := (hw.tendsto (frac x)).comp ht
  rw [wave_frac hx] at hl
  refine hl.congr fun n => ?_
  simp [Function.comp,code,h,point]

end Hubbard.Digit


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
open Digit Pieces
abbrev Span := {x : ℝ // 0 ≤ x}
abbrev Script (D : Type) := List (Span × D)
abbrev Script.Input (X D : Type) := D → Field X

namespace Script
variable {D : Type} {n : ℕ} {v : Input X D} {w : Script D}
abbrev GridGroup (X D : Type) (n : ℕ) := D → X × Bool → Digit.Grid n

def inspect (n : ℕ) (i : D) (p : X × Bool) : Tone (GridGroup X D n) :=
  ⟨⟨⟨fun f => point (f i p),rfl⟩,fun _ _ => rfl⟩,fun _ => point_norm _⟩

def key (n : ℕ) (v : Input X D) : GridGroup X D n :=
  fun i p => code n (v i p)

def deck (n : ℕ) (w : Script D) : List (Frame X (GridGroup X D n)) :=
  w.map fun f => (f.1,inspect n f.2)

def duration (w : Script D) := (w.map fun f => f.1.val).sum

def Bound (Y : Finset X) (v : Input X D) := ∀ i p, p.1 ∉ Y → v i p = 1

def Pure (v : Input X D) := ∀ i p, ‖v i p‖ = 1

omit [Fintype X] in
theorem length_deck :
    length (deck (X:=X) n w) = duration w := by
  simp [length,deck,duration,Function.comp_def]

omit [Fintype X] in
theorem Bound.inside {Y : Finset X} (h : Bound Y v) :
    inside Y (deck n w) (key n v) := by
  intro f hf i hi a
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
  change point (code n (v g.2 (i,a))) = 1
  rw [h _ _ hi,code_one,point_one]



def shadow (n : ℕ) (v : Input X D) : Input X D :=
  fun i => field (inspect n i) (key n v)

def mirror (v : Input X D) : Input X D :=
  fun i p => conj (v i p)

omit [Fintype X] in
theorem Pure.converges (h : Pure v) :
    Tendsto (fun n => shadow n v) atTop (𝓝 v) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun p => Digit.limit (h i p)

omit [Fintype X] in
theorem Pure.inverse (h : Pure v) :
    Tendsto (fun n => mirror (shadow n v)) atTop (𝓝 (mirror v)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun p =>
    (Digit.limit (h i p)).star

def change (u : ℝ) (a : Field X) : Field X := fun p => ((u:ℂ)/2)*(a p - 1)
def bill (t u T : ℝ) (a : Field X) :=
  fee t u T (change u a) (imag (change u a))

variable (G : Lattice X) (t u e T : ℝ)

def view (w : Script D) (v : Input X D) : Operator X :=
  (w.map fun f => Flow.U (tilt G t u e (v f.2)) f.1.val).prod

def expense (w : Script D) (v : Input X D) :=
  (w.map fun f => bill t u T (v f.2) * f.1.val).sum

theorem read_key :
    run G t u e (deck n w) (key n v) = view G t u e w (shadow n v) := by
  induction w with
  | nil => simp [run,view,deck]
  | cons f w ih =>
    simp only [run,deck,List.map_cons,List.prod_cons,Pi.mul_apply,view] at ih ⊢
    rw [ih]
    rfl

theorem read_inv :
    run G t u e (deck n w) (key n v)⁻¹ = view G t u e w (mirror (shadow n v)) := by
  induction w with
  | nil => simp [run,view,deck]
  | cons f w ih =>
    simp only [run,deck,List.map_cons,List.prod_cons,Pi.mul_apply,view] at ih ⊢
    rw [ih]
    have hh : field (inspect n f.2) (key n v)⁻¹ = mirror (shadow n v) f.2 := by
      funext p
      exact Tone.inv ..
    simp only [gate,hh]

theorem expense_key :
    exposure t u T (key n v) (deck n w) = expense t u T w (shadow n v) := by
  simp only [exposure,deck,List.map_map,expense]
  rfl



theorem continuous_bill :
    Continuous (fun a : Field X => bill t u T a) := by
  simp only [bill,fee,weight_imag_eq]
  simp only [weight,change]
  fun_prop

theorem continuous_expense :
    Continuous (fun v : Input X D => expense t u T w v) := by
  induction w with
  | nil => simpa [expense] using (continuous_const (X:=Input X D) (y:=(0:ℝ)))
  | cons f w ih =>
    simp only [expense,List.map_cons,List.sum_cons] at ih ⊢
    exact (((continuous_bill t u T).comp (continuous_apply f.2)).mul continuous_const).add ih

theorem continuous_view :
    Continuous (fun v => view G t u e w v) := by
  induction w with
  | nil => simpa [view] using (continuous_const (X:=Input X D) (y:=(1:Operator X)))
  | cons f w ih =>
    simp only [view,List.map_cons,List.prod_cons] at ih ⊢
    apply Continuous.mul _ ih
    have hc : Continuous (exp : Operator X → Operator X) := continuous_iff_continuousAt.mpr
      fun x => (exp_analytic (𝕂:=ℂ) x).continuousAt
    refine hc.comp (f:=fun v : Input X D => f.1.val • tilt G t u e (v f.2)) ?_
    simp only [tilt,addField]
    fun_prop

theorem Pure.expenses (h : Pure v) :
    Tendsto (fun n => exposure t u T (key n v) (deck n w)) atTop (𝓝 (expense t u T w v)) := by
  simp only [expense_key]
  exact ((continuous_expense t u T).tendsto _).comp h.converges

theorem Pure.views (h : Pure v) :
    Tendsto (fun n => run G t u e (deck n w) (key n v)) atTop (𝓝 (view G t u e w v)) := by
  simp only [read_key]
  exact ((continuous_view G t u e).tendsto _).comp h.converges

theorem Pure.inverses (h : Pure v) :
    Tendsto (fun n => run G t u e (deck n w) (key n v)⁻¹) atTop (𝓝 (view G t u e w (mirror v))) := by
  simp only [read_inv]
  exact ((continuous_view G t u e).tendsto _).comp h.inverse

end Script
end Signal
end Record
end Hubbard.Electron
