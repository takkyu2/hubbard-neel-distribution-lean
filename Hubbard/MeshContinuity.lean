module

public import Hubbard.MeshSymbol

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Weave
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal Trig
variable {m n j k l d h r L H : ℕ} {σ c ρ ε b a u e : ℝ}
variable {M N : Mesh} {p : Plane} {z o y : Site L} {Y : Finset (Site L)}
  {G : Electron.Lattice (Site L)} {C : Space (Site L) → Prop} {K : ℕ} {i : Net M.m} {q : Net N.m}
variable {D T : ℕ} {he : Even (L+3)} {s t : Signal.Index}
variable {A B f x θ ξ : ℝ} {K' : ℕ} {w : Space (Site L)}

variable {ι : Type} [DecidableEq ι]

@[fun_prop] theorem mark_cont (d : ℕ) (s T : Finset ι) :
    Continuous (Trig.mark d s T) := by
  unfold Trig.mark
  apply continuous_finsetProd
  intro i _
  by_cases h : i ∈ T
  · simp only [h,ite_true,seriesPoly]
    fun_prop
  simp only [ite_eq_right h]
  fun_prop

@[fun_prop] theorem skipped_cont (d : ℕ) (F : ℕ → Finset ι) (j : ℕ) :
    Continuous (skipped d F j) := by
  unfold skipped
  fun_prop

@[fun_prop] theorem ticket_cont (d r h : ℕ) (F : ℕ → Finset ι) (j : ℕ) (T : Finset ι) :
    Continuous (ticket d r h F j T) := by
  unfold ticket attempt seriesPoly
  fun_prop

@[fun_prop] theorem sense_cont (v : Site L → ℝ) (a : Vector) : Continuous (sense v a) := by
  unfold sense axisValue
  fun_prop

@[fun_prop] theorem planar_cont (p : Plane) (v : Site L → ℝ) : Continuous (p.planar v) := by
  unfold Plane.planar Plane.z project2 axisValue
  fun_prop

theorem primitive_cont (M : Mesh) (p : Plane) (z : Site L) :
    Continuous (M.panel p z).primitive := by
  unfold Panel.primitive Panel.point Panel.term
  have hb : Continuous (M.panel p z).base := by
    apply continuous_pi
    intro i
    simp only [Panel.base,Mesh.panel,Trig.raw]
    fun_prop
  have ht (j : ℕ) : Continuous ((M.panel p z).coeff j {(M.panel p z).tag j}) :=
    (ticket_cont _ _ _ _ _ _).comp hb
  apply continuous_finsetSum
  intro j _
  exact (ht j).mul ((Complex.continuous_ofReal.comp (sense_cont _ _)).div_const _)

theorem Mesh.raw_cont (M : Mesh) (p : Plane) (z : Site L) :
    Continuous (M.raw p z) := Complex.continuous_re.comp (primitive_cont _ _ _)

theorem Mesh.raw_dep (M : Mesh) (p : Plane) (z : Site L) :
    DependsOn (M.raw p z) (points z M.width) := by
  intro w v hv
  have he (i : Net M.m) (q : Vector) : sense (M.weight z i) q w = sense (M.weight z i) q v := by
    refine sum_congr rfl fun x _ => ?_
    by_cases h : M.weight z i x = 0
    · rw [h,zero_mul,zero_mul]
    rw [hv x (M.location z i (M.support h))]
  have hb : (M.panel p z).base w = (M.panel p z).base v := by
    funext i
    simp only [Panel.base,Mesh.panel,Plane.planar_eq,he]
  have hx (i : Net M.m) : (M.panel p z).x w i = (M.panel p z).x v i := by
    simp only [Mesh.panel,he]
  simp only [Mesh.raw,Panel.primitive,Panel.point,Panel.term,Panel.coeff,hb,hx]

end Hubbard.Weave
