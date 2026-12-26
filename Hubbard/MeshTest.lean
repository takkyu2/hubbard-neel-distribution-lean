module

public import Hubbard.TransferError

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Weave
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal Trig
variable {m n j k l d h r L H : ℕ} {σ c ρ ε b a u e : ℝ}
open Real
variable {P Q v x y z : ℝ}
variable {o z : Site L} {p : Plane} {he : Even (L+3)} {s t : Signal.Index}
  {w : Space (Site L)}

def meets (j : ℕ) (p : Plane) (z : Site L) (c : ℝ) :=
  (model j).admitted p z (j^57) c

def shortAngle (j : ℕ) (p : Plane) (z : Site L) :=
  (model j).angle p z (exp ((j:ℝ)^63))

theorem reflexive (n : ℕ) : Between n n := ⟨le_rfl,by omega⟩

theorem unit_gap (hs : s.1 ≤ 1 ∧ s.2 ≤ 1) (ht : t.1 ≤ 1 ∧ t.2 ≤ 1) : Next 1 s t := by
  unfold Next SmallGap
  omega

theorem Large.level (h : Large n) : 5*exp ((n:ℝ)^63) ≤ major n := by
  apply (e_mul (exp_pos _).le (e_bound (le_refl (5:ℝ))) (le_refl (exp ((n:ℝ)^63)))).trans
  rw [major,exp_le_exp]
  linarith only [one_le_pow₀ h.real_one (n:=63),
    mul_le_mul_of_nonneg_right h.real (pow_nonneg (Nat.cast_nonneg n) 63)]

theorem Between.visible (hj : Between n j) (h : Large n)
    (hL : side n ≤ L+3) (he : Even (L+3)) (hσ : 0 < σ)
    (hc : Certified c σ j) (ho : s.1 ≤ 1 ∧ s.2 ≤ 1)
    (hp : meets j p (walk o s) c w) :
    shortAngle j p (walk o s) w = (model j).raw p (walk o s) w :=
  Calibrated.clipped hc ((hj.place h ho hL).inside o) hσ hp
    ((reflexive j).cost (hj.large h)) he

/-- One and the same test for all records. Its bound holds on the whole
measurement space. Its approximation holds if both meshes are admissible. -/
theorem test (h : Large n) (he : Even (L+3)) (hL : side n ≤ L+3) (hx : logSize n x)
    (hσ : 0 < σ) (hn : 4 ≤ σ*n) (hj : Between n j) (hk : Between n k)
    (cj : Certified c σ j) (ck : Certified c σ k)
    (p : Plane) (o : Site L) (hs : s.1 ≤ 1 ∧ s.2 ≤ 1) (ht : t.1 ≤ 1 ∧ t.2 ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∃ F, GridTest (squareBox he) p.axis (points o (side n))
      (pathSize n) N (x^((-86:ℝ)/100)) (x^((109:ℝ)/100)) (major n) F ∧
      (∀ w, |F w| ≤ major n) ∧ ∀ w, meets j p (walk o s) c w → meets k p (walk o t) c w →
        |shortAngle k p (walk o t) w - shortAngle j p (walk o s) w - F w| ≤ exp (-((n:ℝ)^102)) := by
  have ha := hj.transfer hk h
  have hb := h.level
  have hh := Placed.symbol (H:=pathSize n) he p o (hj.place h hs hL) (hk.place h ht hL)
    le_rfl (unit_gap hs ht) (hj.into hk h) (hk.into hj h) hσ cj ck (by positivity : 0 ≤ (n:ℝ)^109)
    (hx.phase h) hx.total
  filter_upwards [hh] with N h'
  obtain ⟨F,hF,hF',hE⟩ := h'
  unfold allowance at ha
  refine ⟨F,hF.mono ?_,fun w => (hF' w).trans ?_,fun w hs' ht' => ?_⟩
  · linarith only [ha,hb,exp_pos ((n:ℝ)^63)]
  · linarith only [ha,hb,exp_pos ((n:ℝ)^63)]
  rw [hj.visible h hL he hσ cj hs hs',hk.visible h hL he hσ ck ht ht']
  exact (hE w hs' ht').trans (hj.err hk h hσ hn)

end Hubbard.Weave
