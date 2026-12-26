module

public import Hubbard.Euler

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Axis
open Fermion Electron

variable {X M : Type} [Fintype X] [Fintype M] (u : X ↪ M)

def T (b : Bool) : Op M := ∑ i, ladder (u i) b
def J : Op M := (1/2:ℂ) • (T u true - T u false)
def N : Op M := ∑ i, hop (u i) (u i)

def Z (i : M) : Op M := hop i i - (1/2:ℂ) • (1:Op M)
def S (i : M) : Op M := (1/2:ℂ) • (ladder i true + ladder i false)

theorem T_adj (b : Bool) : (T u b)ᴴ = T u (!b) := by
  simp only [T,Matrix.conjTranspose_sum,ladder_adj]

theorem J_adj : (J u)ᴴ = -J u := by
  simp [J,Matrix.conjTranspose_smul,T_adj,← smul_neg]

theorem T_letter (b c : Bool) (i : X) :
    bracket (T u b) (ladder (u i) c) = bracket (ladder (u i) b) (ladder (u i) c) := by
  rw [T,sum_bracket,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  exact fun j _ hj => sub_eq_zero.mpr (ladder_commute (u.injective.ne hj) b c)

theorem N_letter (b : Bool) (i : X) : bracket (N u) (ladder (u i) b) =
    (if b then (1:ℂ) else -1) • ladder (u i) b := by
  rw [N,sum_bracket,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact site_charge _ _
  intro j _ hj
  have hh (c : Bool) : Commute (ladder (u j) c) (ladder (u i) b) :=
    ladder_commute (u.injective.ne hj) c b
  exact sub_eq_zero.mpr ((hh true).mul_left (hh false)).eq

theorem T_pair (i : M) : bracket (ladder i true) (ladder i false) = (2:ℂ) • Z i := by
  rw [bracket,eq_sub_of_add_eq (anti_commute _),Z,hop]
  module

theorem J_letter (b : Bool) (i : X) : bracket (J u) (ladder (u i) b) = Z (u i) := by
  have he : bracket (ladder (u i) false) (ladder (u i) true) = -(2:ℂ) • Z (u i) := by
    rw [neg_smul,← T_pair,bracket,bracket,neg_sub]
  have h (A : Op M) : bracket A A = 0 := sub_self _
  rw [J,bdiff,T_letter,T_letter]
  cases b
  · rw [T_pair,h]; module
  rw [he,h]; module

theorem J_S (i : X) : bracket (J u) (S (u i)) = Z (u i) := by
  rw [S,bracket_smul,bracket_add,J_letter,J_letter]; module

theorem J_Z (i : X) : bracket (J u) (Z (u i)) = -S (u i) := by
  have he (b) : bracket (ladder (u i) b) (hop (u i) (u i)) =
      -((if b then (1:ℂ) else -1) • ladder (u i) b) := by
    rw [bracket,← site_charge,neg_sub]
  have ht (b) : bracket (T u b) (hop (u i) (u i)) =
      bracket (ladder (u i) b) (hop (u i) (u i)) := by
    rw [hop,bracket_mul,T_letter,T_letter,bracket_mul]
  have h : bracket (J u) 1 = 0 := by simp [bracket]
  rw [Z,bracket_sub,bracket_smul,h,smul_zero,sub_zero,J,bdiff,ht,ht,he,he,S]
  simp only [ite_true,Bool.false_eq_true,ite_false]
  module

theorem J_skew (i : X) :
    bracket (J u) (ladder (u i) true - ladder (u i) false) = 0 := by
  rw [bracket_sub,J_letter,J_letter,sub_self]

end Hubbard.Axis

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Axis
open Fermion Electron

variable {X M : Type} [Fintype X] [Fintype M] (u : X ↪ M)

theorem circle {a b : ℝ} (h : a^2+b^2=1) :
    ∃ t : ℝ, Real.cos t = a^2-b^2 ∧ Real.sin t = 2*a*b := by
  let z : ℂ := ⟨a,b⟩
  have hn : ‖z‖ = 1 := by
    have hz : ‖z‖^2 = 1 := by rw [Complex.sq_norm,Complex.normSq_apply]; dsimp [z]; nlinarith
    nlinarith [norm_nonneg z]
  have hc : Real.cos z.arg = a := by simpa only [hn,one_mul] using z.norm_mul_cos_arg
  have hs : Real.sin z.arg = b := by simpa only [hn,one_mul] using z.norm_mul_sin_arg
  exact ⟨z.arg+z.arg,by rw [Real.cos_add,hc,hs]; ring,by rw [Real.sin_add,hc,hs]; ring⟩

theorem J_changed {a b t : ℝ} (h : a^2+b^2 = 1) (hc : Real.cos t = a^2-b^2)
    (hs : Real.sin t = 2*a*b) (i : X) (c : Bool) :
    act (Flow.U (J u) t) (ladder (u i) c) = changed (u i) c a b := by
  let Y := ladder (u i) true - ladder (u i) false
  let z : ℂ := if c then 1/2 else -1/2
  have he : ladder (u i) c = S (u i) + z • Y := by
    dsimp [S,z,Y]
    cases c <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;> module
  have hr : (a:ℂ)^2 + (b:ℂ)^2 = 1 := by exact_mod_cast h
  rw [he,act_add,act_smul,Flow.stay (J_adj u) (J_skew u i),
    Flow.reverse (J_adj u) (J_Z u i) (J_S u i),hc,hs]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow,
    S,Z,z,changed,two_smul]
  have hn : (-1/2:ℂ) = -(((a:ℂ)^2+(b:ℂ)^2)/2) := by rw [hr,neg_div]
  cases c
  · simp only [Bool.false_eq_true,ite_false,Bool.not_false]
    rw [hn]
    module
  simp only [ite_true,Bool.not_true]
  have hh' : (1/2:ℂ) • Y = (((a:ℂ)^2+(b:ℂ)^2)/2) • Y := by rw [hr]
  change _ + (1/2:ℂ) • Y = _
  rw [hh']
  dsimp only [Y]
  module

def Moments (ψ : Wave M) : Table X := fun w => pureMoments ψ (relabel u w)

def singlet (ψ : Wave M) : Prop := ∀ b, T u b *ᵥ ψ = 0

omit [Fintype X] in
theorem spin_aux (a b : ℝ) {V : Op M} (hV : IsGate V)
    (hv : ∀ i c, act V (ladder (u i) c) = changed (u i) c a b)
    (ψ : Wave M) (A : Op M) (w : Word X) :
    XY.spin a b (fun q => ev ψ (A * wordOp (relabel u q))) w =
      ev ψ (A * act V (wordOp (relabel u w))) := by
  induction w generalizing A with
  | nil => simp [XY.spin,hV.one]
  | cons z w ih =>
    obtain ⟨i,c⟩ := z
    have he (p : Word X) : prependWord p (fun q => ev ψ (A * wordOp (relabel u q))) =
        fun q => ev ψ (A * wordOp (relabel u p) * wordOp (relabel u q)) := by
      funext q
      simp [prependWord,relabel,wordOp_append,mul_assoc]
    rw [XY.spin,he,he,he,ih,ih,ih,ih,relabel_cons u i c w,wordOp_cons (u i) c (relabel u w),hV.act_mul,hv,changed]
    simp only [relabel_cons,relabel_nil,wordOp_cons,wordOp_nil,mul_one,hop,two_smul,mul_add,mul_sub,
      add_mul,sub_mul,Matrix.mul_smul,Matrix.smul_mul,one_mul,ev_add,ev_sub,ev_smul,mul_assoc]
    ring

theorem singlet.spin {ψ : Wave M} (h : singlet u ψ) {a b : ℝ} (he : a^2+b^2=1) :
    XY.spin a b (Moments u ψ) = Moments u ψ := by
  obtain ⟨t,hc,hs⟩ := circle he
  have hj : J u *ᵥ ψ = 0 := by
    rw [J,Matrix.smul_mulVec,Matrix.sub_mulVec,h,h,sub_zero,smul_zero]
  funext w
  have hl := spin_aux u a b (Flow.gate (J_adj u) t) (J_changed u he hc hs) ψ 1 w
  simpa only [one_mul,act,← ev_post,Flow.fixes hj] using! hl

end Hubbard.Axis

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Axis
open Fermion Electron

variable {X M : Type} [Fintype X] [Fintype M] (u : X ↪ M)

theorem double : bracket (T u true) (T u false) =
    (2:ℂ) • N u - (Fintype.card X:ℂ) • (1:Op M) := by
  conv_lhs => rhs; rw [T]
  rw [bracket_sum]
  simp only [T_letter,T_pair,Z,smul_sub,smul_smul]
  norm_num [Finset.sum_sub_distrib,N,Finset.smul_sum,Nat.cast_smul_eq_nsmul,nsmul_eq_mul]

theorem N_word (w : Word X) : bracket (N u) (wordOp (relabel u w)) =
    (diff w:ℂ) • wordOp (relabel u w) := by
  induction w with
  | nil => simp [diff,bracket]
  | cons z w ih =>
    obtain ⟨i,b⟩ := z
    have he : (diff ((i,b)::w) : ℂ) = (if b then 1 else -1) + (diff w : ℂ) := by
      cases b <;> simp [diff]
    rw [relabel_cons,wordOp_cons,bracket_mul,ih,N_letter,he,add_smul,
      Matrix.mul_smul,Matrix.smul_mul]

theorem singlet.comm {ψ : Wave M} (h : singlet u ψ) (A : Op M) :
    ev ψ (bracket (N u) A) = 0 := by
  let B := bracket (T u true) (T u false)
  have hB : B *ᵥ ψ = 0 := by
    simp only [B,bracket,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,h _,Matrix.mulVec_zero,sub_zero]
  have ha : Bᴴ = B := by
    simp only [B,bracket,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,T_adj,Bool.not_true,Bool.not_false]
  have hb : ev ψ (bracket B A) = 0 := by
    rw [bracket,ev_sub,ev_zero_right hB,ev_zero_left (T:=B) (by rwa [ha]),sub_zero]
  have he : bracket B A = (2:ℂ) • bracket (N u) A := by
    simp only [B,double,bracket,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_sub]
    abel
  rw [he,ev_smul] at hb
  exact (mul_eq_zero.mp hb).resolve_left (by norm_num)

theorem singlet.phase {ψ : Wave M} (h : singlet u ψ) {z : ℂ} (hz : ‖z‖ = 1) :
    rotate (fun _ => z) (Moments u ψ) = Moments u ψ := by
  funext w
  rw [rotate,phase_constant hz]
  by_cases hw : diff w = 0
  · rw [hw,neg_zero,zpow_zero,one_mul]
  have hh := h.comm u (wordOp (relabel u w))
  rw [N_word,ev_smul] at hh
  have he : Moments u ψ w = 0 := (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast hw)
  rw [he,mul_zero]

end Hubbard.Axis
