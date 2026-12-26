module

public import Hubbard.SignalStrength

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass.Scaling
open Electron Electron.Readout Rotations Record Trig Weave Flux Cascade
variable {c C x b y z m h σ δ η α β u v w d t : ℝ}
    {i j k l a r n H N L p : ℕ} {A : Stage} {B : Allowance} {P : Atlas}
    {F : Finset Plane}
variable {Q : Design}

set_option maxRecDepth 4096

theorem rooms (Q : Design) :
    ∀ᶠ r : ℕ in atTop, ∀ H, Room (Q.stage H r) := by
  filter_upwards [resources Q,small_terms,signal_strength Q] with r g ht hs
  intro H
  have hr := g.span.tall
  have hl : exp (-((mesh r:ℝ)^70)/8) ≤ (Q.stage H r).level :=
    (hr.escape ht).trans ((div_le_div_of_nonneg_right Q.charge_one
      (by positivity : 0 ≤ (mesh r:ℝ)^405)).trans (hs H))
  refine ⟨g.fees H,?_,hl,?_,hr.spread,?_⟩
  · change powR (logEdge r) (-1/10000) ≤ _
    apply le_trans _ hl
    rw [powR,exp_le_exp]
    linarith only [hr.log_floor,logEdge_nn r]
  · change 256*major (mesh r) ≤ exp ((mesh r:ℝ)^70/8)
    have h : 0 < major (mesh r) := exp_pos _
    linarith only [hr.major_cost,h]
  change 129*(↑(2^r:ℕ)/(mesh r:ℝ)^405)*Q.C +
    (64*↑(2^r:ℕ):ℝ)^2 * exp (-(mesh r:ℝ)^102) ≤
    ↑(2^r:ℕ)*(Q.stage H r).level/8
  apply le_trans (add_le_add_right (hr.fine_error ht) _)
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hs H) (Nat.cast_nonneg (α:=ℝ) (2^r))) (by norm_num : (0:ℝ) ≤ 8))
  rw [chargeSize]
  exact le_of_eq (by ring)

theorem prepared (Q : Design) :
    ∀ᶠ r : ℕ in atTop, ∀ {H L}, Enough H → H < r → 128*2^r ≤ L+3 →
      Prepared (Q.stage H r) (Q.funds H r) L := by
  filter_upwards [resources Q,choices Q,scans Q,rooms Q] with r g hc hs ht
  intro H L hH hr hl
  have hm := g.span.tall
  exact ⟨⟨g.funded hH hr hl,g.span.regime hH hl,hm.budget Q H hl,hs H,ht H⟩,
    hc H,hm.margin_top Q H,hm.margin_fine Q H⟩

end Hubbard.Compass.Scaling
