module

public import Hubbard.Displacement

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

def clear (Y : Finset (Site L)) (d : ℕ) (v : Marking (Site L) S) (s : S) : Field (Site L) :=
  fun p => if p.1 ∈ Halo.grow Y d then 1 else (v p).val s

def quiet (Y : Finset (Site L)) (d : ℕ) (w : List (Frame (Site L) S)) (s : S) : Prop :=
  ∀ f ∈ w, ∀ x ∈ Halo.grow Y d, ∀ a, (f.2 (x,a)).val s = 1

def inside (Y : Finset X) (w : List (Frame X S)) (k : S) : Prop :=
  ∀ f ∈ w, ∀ x ∉ Y, ∀ a, (f.2 (x,a)).val k = 1

def spread (F : J → Bank S) (w : List (Frame X S)) : Prop :=
  ∀ f ∈ w, ∀ i, Width F 1 (fun s => fun a => (f.2 (i,a)).val s)

def shiftBy (u : ℝ) (v : Marking X S) (k : S) : Field X :=
  fun p => ((u:ℂ)/2)*((v p).val k-1)

def imag (a : Field X) : Field X := fun p => ((a p).im:ℂ)*Complex.I

variable {F Y d} {w : List (Frame (Site L) S)} {k s : S}
omit [Fintype X] in
theorem imag_skew (a : Field X) (p) : conj (imag a p) = -imag a p := by
  simp [imag]

omit [Fintype S] in
theorem quiet_one : quiet Y d w (1 : S) := fun _ _ _ _ _ => map_one _

omit [Fintype S] in
theorem clear_eq (h : quiet Y d w s) {f : Frame (Site L) S} (hf : f ∈ w) :
    clear Y d f.2 s = field f.2 s := by
  ext p : 1
  rw [clear,field]
  split
  · exact (h f hf _ (by assumption) _).symm
  rfl

omit [Fintype S] in
theorem spread.admissible (h : spread F w) {f : Frame (Site L) S} (hf : f ∈ w) :
    Signal.Admissible F Y d (clear Y d f.2) := by
  refine ⟨?_,?_,?_⟩
  · intro s p
    unfold clear
    split
    · exact norm_one
    exact Tone.unit ..
  · intro i
    obtain ⟨T,ht,hr⟩ := h f hf i
    refine ⟨T,ht,fun j hj l s => ?_⟩
    funext a
    simp only [clear,congrFun (hr j hj l s) a]
  intro i hi s t a
  simp [clear,hi]

omit [Fintype S] [Fintype X] in
theorem inside.inv {Z : Finset X} {v : List (Frame X S)} (h : inside Z v k) :
    inside Z v (k⁻¹) := by
  intro f hf i hi a
  rw [Tone.inv,h f hf i hi a,map_one]

omit [Fintype S] in
theorem inside.locality (h : inside Y w k) {f : Frame (Site L) S} (hf : f ∈ w) :
    Local Y (shiftBy u f.2 k) := by
  intro p hp
  simp [shiftBy,h f hf _ hp _]


variable {t u e he}
def normal (he : Even (L+3)) (Y : Finset (Site L)) (d : ℕ) (t u e : ℝ)
    (f : Frame (Site L) S) : ℂ × (S → Operator (Site L)) :=
  (f.1.val,base t u e he (clear Y d f.2))

def shifted (he : Even (L+3)) (Y : Finset (Site L)) (d : ℕ) (t u e : ℝ) (k : S)
    (f : Frame (Site L) S) : ℂ × (S → Operator (Site L)) :=
  (f.1.val,base t u e he (clear Y d f.2) + fixed S (device (shiftBy u f.2 k)))

omit [Fintype S] in
theorem spread.valid (h : spread F w) :
    Signal.valid F he Y d t u e (w.map (normal he Y d t u e)) := by
  intro p hp
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
  exact ⟨_,h.admissible hf,rfl⟩

omit [Fintype S] in
theorem normal_clock :
    Circuit.clock (w.map (normal he Y d t u e)) = length w := by
  simp only [Circuit.clock,normal,List.map_map,length,Function.comp_def,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Subtype.property _)]

omit [Fintype S] in
theorem shift_eq (hs : quiet Y d w s) (hk : inside Y w k)
    {f : Frame (Site L) S} (hf : f ∈ w) :
    (shifted he Y d t u e k f).2 s =
      tilt (squareBox he) t u e (field f.2 (k*s)) := by
  change tilt _ _ _ _ (clear Y d f.2 s) + device (shiftBy _ _ _) = _
  rw [clear_eq hs hf,tilt_shift _ _ _ _ (field f.2 (k*s)) (field f.2 s)]
  congr 2
  funext p
  simp only [field,shiftBy,map_mul]
  by_cases hp : p.1 ∈ Y
  · rw [hs f hf _ (Halo.self Y d hp) _,mul_one]
  rw [hk f hf _ hp _,one_mul,sub_self,sub_self]

theorem normal_eq (hs : quiet Y d w s) :
    process (w.map (normal he Y d t u e)) s = run (squareBox he) t u e w s := by
  rw [process,point_prod,run,point_prod]
  simp only [List.map_map,Function.comp_def,U_point]
  refine congrArg List.prod (List.map_congr_left fun f hf => ?_)
  simp only [normal,base,clear_eq hs hf,gate,Motion.U,Flow.U,Complex.coe_smul]

theorem shifted_eq (hs : quiet Y d w s) (hk : inside Y w k) :
    process (w.map (shifted he Y d t u e k)) s = run (squareBox he) t u e w (k*s) := by
  rw [process,point_prod,run,point_prod]
  simp only [List.map_map,Function.comp_def,U_point]
  refine congrArg List.prod (List.map_congr_left fun f hf => ?_)
  rw [shift_eq hs hk hf]
  simp only [shifted,gate,Motion.U,Flow.U,Complex.coe_smul]

end Signal
end Record
end Hubbard.Electron
