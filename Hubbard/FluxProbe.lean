module

public import Hubbard.SlideFlux

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R P E U V : Finset X} {f g a b w : X → ℝ}
  {A B C M δ ε : ℝ} {τ : X → X} {locked : Prop}
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal
variable {n L l j k d : ℕ} {z o : Site L} {s t : Signal.Index} {W : Finset (Site L)}

def frozen (z : Site L) (l : ℕ) (y : Site L) := if y ∈ points z l then (1/(l:ℝ)) else 0

theorem fixed_current (z : Site L) (hl : 1 ≤ l) :
    Current W (frozen z l) (shift 0) False (1/l) := by
  have h₁ : (1:ℝ) ≤ l := by exact_mod_cast hl
  have h₂ : 0 ≤ 1/(l:ℝ) := by positivity
  rw [shift_zero]
  apply same_point h₂ ((div_le_iff₀ (by linarith : 0 < (l:ℝ))).mpr (by linarith))
  intro x _
  unfold frozen
  split
  · rw [abs_of_nonneg h₂]
  rwa [abs_zero]

theorem fixed_eval (hz : points z l ⊆ W) (f g : Site L → ℝ) :
    pairing W (frozen z l) (shift 0) f g =
      (l:ℝ) * (Signal.block z l g - Signal.block z l f) := by
  simp only [pairing,shift_zero,id_eq,frozen,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hz,← mul_sum,sum_sub_distrib,Signal.block]
  by_cases hl : l = 0
  · simp [hl]
  field_simp

/-- The two endpoint charts coincide on spatial tests. A change of mesh at
fixed location uses the zero translation. -/
structure Probe (W : Finset (Site L)) (n l : ℕ) where
  offset : Signal.Index
  short : offset.1 ≤ 1 ∧ offset.2 ≤ 1
  left : ℕ
  right : ℕ
  lo : Weave.Between n left
  hi : Weave.Between n right
  weight : Site L → ℝ
  linked : Prop
  eq : linked → left = right
  flow : Current W weight (shift offset) linked (1/l)

def Probe.value (P : Probe W n l) (G : ℕ → Site L → ℝ) :=
  pairing W P.weight (shift P.offset) (G P.left) (G P.right)

def Probe.reverse (P : Probe W n l) : Probe W n l :=
  { P with weight := -P.weight, flow := P.flow.neg }

theorem Probe.reverse_value (P : Probe W n l) (G : ℕ → Site L → ℝ) :
    P.reverse.value G = -P.value G := by simp [Probe.reverse,value,pairing]

theorem moving_probe (h : ∀ i ≤ d, points (walk z (i • s)) l ⊆ W)
    (hl : 0 < l) (hd : d ≤ l) (hs : s.1 ≤ 1 ∧ s.2 ≤ 1) (hj : Weave.Between n j) :
    ∃ P : Probe W n l, ∀ G, P.value G =
      (l:ℝ) * (Signal.block (walk z (d • s)) l (G j) - Signal.block z l (G j)) :=
  ⟨⟨s,hs,j,j,hj,hj,transport (slide z s l) d (1/l),True,fun _ => rfl,slide_subset h hl hd⟩,
    fun G => slide_eval h (G j)⟩

theorem fixed_probe (hz : points z l ⊆ W) (hl : 1 ≤ l)
    (hj : Weave.Between n j) (hk : Weave.Between n k) :
    ∃ P : Probe W n l, ∀ G, P.value G =
      (l:ℝ) * (Signal.block z l (G k) - Signal.block z l (G j)) :=
  ⟨⟨0,by simp,j,k,hj,hk,frozen z l,False,False.elim,fixed_current z hl⟩,
    fun G => fixed_eval hz (G j) (G k)⟩

theorem signed_probe (P : Probe W n l) (G : ℕ → Site L → ℝ) :
    ∃ Q : Probe W n l, Q.value G = |P.value G| := by
  rcases le_total 0 (P.value G) with h|h
  · exact ⟨P,(abs_of_nonneg h).symm⟩
  exact ⟨P.reverse,(P.reverse_value G).trans (abs_of_nonpos h).symm⟩

end Hubbard.Flux
