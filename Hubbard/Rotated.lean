module

public import Hubbard.Reference
public import Hubbard.Response
public import Hubbard.Sharp
public import Hubbard.Expansion

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open Exchange
variable {o p : Ordering X} {f : X ≃ X} {U : Operator X} {G : Lattice X}

theorem Moved.gen (h : Moved o p f U) (i j : X) :
    act U (Exchange.gen o (f i) (f j)) = Exchange.gen p i j := by
  simp only [Exchange.gen,make,active,good,Exchange.transfer,link,act_sub,act_adj,act_sum,act_add,
    h.gate.act_mul,h.gate.one,h.bad,h.bilin]

theorem Moved.generator (h : Moved o p f U) (hg : G.Sym f) :
    act U (sum G (Exchange.gen o)) = sum G (Exchange.gen p) := by
  simp only [sum,Fintype.sum_prod_type,Exchange.tip]
  rw [← Equiv.sum_comp f (fun i => ∑ a, Exchange.gen o i (G.next i a)),act_sum]
  simp only [act_sum,hg _,h.gen]

theorem Moved.reverse (h : Moved o o f U) (hg : G.Sym f) (r : ℝ) :
    act U (Flow.U (-sum G (Exchange.gen o)) r) = Flow.U (-sum G (Exchange.gen o)) r := by
  have ha : Commute (sum G (Exchange.gen o)) U := by
    have hb := congrArg (fun x => U*x) (h.generator hg)
    simp only [act,← mul_assoc,h.gate.rev,one_mul] at hb
    exact hb
  exact h.gate.fixed (ha.neg_left.smul_left r).exp_left

end Hubbard.Electron

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Electron

namespace Sample
open XY.Square
variable (s : Sample)

open Electron.Exchange Fermion
open scoped Matrix.Norms.L2Operator

def generator := Exchange.sum s.G (gen s.o)
def reverseGate := Flow.U (-s.generator) s.rate
def rotated := s.reverseGate *ᵥ s.v

theorem gen_adj : s.generatorᴴ = -s.generator := sum_gen_adj s.o s.G

theorem gate_back : s.reverseGate = (Flow.U s.generator s.rate)ᴴ := (Flow.adj s.gen_adj _).symm

theorem gate_rev : IsGate s.reverseGate := by
  rw [gate_back]
  exact (Flow.gate s.gen_adj _).adj

theorem rot_norm : mass s.rotated = 1 := (act_norm s.gate_rev s.v).trans s.gs.1

theorem rot_back : Flow.U s.generator s.rate *ᵥ s.rotated = s.v := by
  rw [rotated,gate_back,Matrix.mulVec_mulVec,(Flow.gate s.gen_adj _).rev,Matrix.one_mulVec]

theorem rot_half : Half s.o s.rotated := by
  have hc : Commute (N s.o true + N s.o false) (-s.generator) := (N_sum_gen s.o s.G).neg_right
  exact comm_eigen (hc.smul_right s.rate).exp_right.symm s.gs.2.1

theorem rot_uniform (i j : s.sites) : ev s.rotated (bad i) = ev s.rotated (bad j) := by
  obtain ⟨U,hU⟩ := moved s.o s.o (Equiv.addLeft (i-j))
  have he := hU.expect (square_sym s.even (i-j)) s.gs (volume_even s.even)
    (square_connected s.even) s.ht s.hu (squareMatching s.even) s.gs
    (act s.reverseGate (bad (Equiv.addLeft (i-j) j)))
  have hr : act U s.reverseGate = s.reverseGate := hU.reverse (square_sym s.even (i-j)) _
  have ha (B : Operator s.sites) :
      act U (act s.reverseGate B) = act s.reverseGate (act U B) := by
    change act U (s.reverseGateᴴ * B * s.reverseGate) = _
    rw [hU.gate.act_mul,hU.gate.act_mul,act_adj,hr]; rfl
  rw [ha,hU.bad] at he
  rw [rotated,ev_post,ev_post]
  simpa [act] using he



def amplitude := Real.sqrt (2 * (ev s.rotated (doublons s.o)).re / XY.volume s.L)

theorem amp_nn : 0 ≤ s.amplitude := Real.sqrt_nonneg _

theorem amp_sq : s.amplitude^2 = 2 * (ev s.rotated (doublons s.o)).re / XY.volume s.L :=
  Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (D_nonneg _ _)) (volume_pos _).le)

theorem rot_local (i : s.sites) : (ev s.rotated (bad i)).re = s.amplitude^2 := by
  have he := congrArg Complex.re (Half.defect_total s.o s.rot_half s.rot_norm)
  simp only [Complex.re_sum,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at he
  rw [s.amp_sq,← he]
  have eq : ∀ j : s.sites, (ev s.rotated (bad j)).re = (ev s.rotated (bad i)).re :=
    fun j => congrArg Complex.re (s.rot_uniform j i)
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [XY.volume,mul_div_cancel_left₀ _ (by positivity)]

theorem rot_sparse : Sparse s.rotated s.amplitude := by
  intro i
  rw [← Real.sqrt_sq (norm_nonneg _),Bound.vec_mass,mass_proj _ (bad_adj _) (bad_sq _),
    s.rot_local,Real.sqrt_sq s.amp_nn]

def spinRot := s.V *ᵥ s.rotated

theorem rot_encoded : mass s.spinRot = 1 := (act_norm s.dec.unit s.rotated).trans s.rot_norm

theorem turned_rot : turned s.G s.o s.rotated s.rate =
    (ev s.v (doublons s.o)).re - s.rate * (ev s.v (hopping s.G s.o)).re := by
  have h := s.rot_back
  unfold generator at h
  simp only [turned,Flow.obs,h]



def gap := heisEnergy (Box.mean s.spinRot) - Torus.heisMinimum s.L

theorem gap_nn : 0 ≤ s.gap := by
  apply nonneg_of_mul_nonneg_right _ (volume_pos s.L)
  rw [gap,← Infrared.split_excess _ s.rot_encoded]
  exact Finset.sum_nonneg fun _ _ => Reference.excess_nn s.even _

theorem rate_pos : 0 < s.rate := div_pos s.ht s.hu

theorem combined (hr : s.rate ≤ 1/64) :
    s.amplitude^2/4 + 4*s.rate^2*s.gap ≤
      34816*s.amplitude*s.rate^2 + 805306368*s.rate^4 := by
  obtain ⟨φ,hn,hs,hg⟩ := Exchange.trial s.even s.o
  have hu := turned_upper s.even s.o hn hs s.rate_pos.le hr
  have hl := turned_lower s.even s.o s.rot_sparse s.rot_norm s.rot_half s.amp_nn s.rate_pos.le hr
  have he : turned s.G s.o s.rotated s.rate ≤ turned s.G s.o φ s.rate := by
    rw [s.turned_rot]
    exact trial_scaled s.even s.o s.gs s.hu hn hs _ rfl
  rw [hg,quartic] at hu
  rw [effective_sum s.even s.o s.rot_norm s.dec,quartic] at hl
  have hd := (eq_div_iff (volume_pos _).ne').mp s.amp_sq
  apply le_of_mul_le_mul_right _ (volume_pos s.L)
  unfold gap spinRot
  change turned (squareBox s.even) _ _ _ ≤ turned (squareBox s.even) _ _ _ at he
  linarith only [hu,hl,he,hd]

theorem divided (hr : s.rate ≤ 1/64) :
    s.amplitude^2/8 + 4*s.rate^2*s.gap ≤ 3229614080*s.rate^4 := by
  linarith only [s.combined hr,sq_nonneg (s.amplitude - 139264*s.rate^2)]

theorem amplitude_bound (hr : s.rate ≤ 1/64) :
    s.amplitude ≤ 262144*s.rate^2 := by
  have h := s.divided hr
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h,mul_nonneg (show 0 ≤ 4*s.rate^2 by positivity) s.gap_nn, sq_nonneg (s.rate^2)]

theorem gap_bound (hr : s.rate ≤ 1/64) :
    s.gap ≤ (32768*s.rate)^2 := by
  apply le_of_mul_le_mul_left _ (pow_pos s.rate_pos 2)
  linarith only [s.divided hr,sq_nonneg s.amplitude,sq_nonneg (s.rate^2)]
end Sample
end Hubbard
