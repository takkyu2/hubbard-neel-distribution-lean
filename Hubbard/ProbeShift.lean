module

public import Hubbard.Parity

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

namespace Exchange
variable (o : Ordering X)



def probeZ (i : X) := n o i true - (1/2:ℂ) • (1:Operator X)

theorem probe_action (i : X) (ψ : Ket X) (σ : Config (Mode X)) :
    (probeZ o i *ᵥ ψ) σ = (bitZ σ i : ℂ) * ψ σ := by
  rw [probeZ,n_eq,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,number_action]
  cases h : σ (i,true) <;> simp [bitZ,h]; ring

theorem probe_prod (i j : X) :
    probeZ o i * probeZ o j = read (fun σ => bitZ σ i * bitZ σ j) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [← Matrix.mulVec_mulVec,probe_action,probe_action,read_action,Complex.ofReal_mul,mul_assoc]

theorem probe_bound (i j : X) : ‖probeZ o i * probeZ o j‖ ≤ 1 := by
  rw [probe_prod]
  apply Bound.diag (by norm_num)
  intro σ
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,bitZ_abs,bitZ_abs]
  norm_num

theorem probe_bad (i j : X) : Commute (bad i) (probeZ o j) := by
  rw [probeZ]
  exact (bad_n o _ _ _).sub_right ((Commute.one_right _).smul_right _)

theorem probe_away {i j k : X} (a : i ≠ j) (b : i ≠ k) :
    Commute (probeZ o i) (gen o j k) := by
  refine gen_built o j k _ (probe_bad o j i).symm (probe_bad o k i).symm ?_
  rw [probeZ]
  refine Commute.sub_left ?_ ((Commute.one_left _).smul_left _)
  apply sub_eq_zero.mp
  change bracket _ _ = _
  simp [n,transfer,link,bilinear,create,destroy,bracket_add,bracket_E_E,a,b]



end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

namespace Exchange

variable {L : ℕ} (he : Even (L+3)) (o : Ordering (Site L))
local notation "G" => squareBox he
local notation "Y" => Site L



def touching (i j : Y) := fan i ∪ fan j

theorem touches (i j : Y) : ((touching i j).card:ℝ) ≤ 8 := by
  exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add (fan_bound i) (fan_bound j))

local notation "A" => sum G (gen o)
local notation "J" => term he (gen o)
local notation "F" => probeZ o

theorem probe_far {i j : Y} {e : Bond L} (h : e ∉ touching i j) :
    Commute (F i * F j) (J e) := by
  simp only [touching,Finset.mem_union,not_or] at h
  have hs : ∀ x, e ∉ fan x → Commute (F x) (J e) := by
    intro x hx
    apply probe_away
    · intro hh; exact hx (hh.symm ▸ fan_start e)
    intro hh; exact hx (hh.symm ▸ fan_end he e)
  exact (hs i h.1).mul_left (hs j h.2)

theorem probe_local (i j : Y) :
    bracket (F i * F j) A = ∑ e ∈ touching i j, bracket (F i * F j) (J e) := by
  rw [sum,bracket_sum]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ h
  exact sub_eq_zero.mpr (probe_far he o h).eq

theorem probe_derivative {ψ : Ket (Site L)} {p : ℝ}
    (hn : mass ψ = 1) (hs : Sparse ψ p) (hp : 0 ≤ p) (i j : Y) :
    |(ev ψ (bracket (F i * F j) A)).re| ≤ 256*p := by
  rw [probe_local,ev_sum,Complex.re_sum]
  have hh (e : Bond L) :
      |(ev ψ (bracket (F i * F j) (J e))).re| ≤ 32*p := by
    have hx := (gen_flip o ((squareBox he).ne e.1 e.2)).right
      ((probe_bad o _ i).mul_right (probe_bad o _ j))
    exact (hx.estimate hs hn (Bound.comm (probe_bound o i j) (gen_norm o _ _))).trans_eq (by ring)
  have hh' := Finset.sum_le_card_nsmul (touching i j) _ _ fun e _ => hh e
  rw [nsmul_eq_mul] at hh'
  exact (Finset.abs_sum_le_sum_abs _ _).trans (hh'.trans
    ((mul_le_mul_of_nonneg_right (touches i j) (by positivity)).trans_eq (by ring)))

theorem probe_second (i j : Y) : ‖bracket (bracket (F i * F j) A) A‖ ≤ 32768 := by
  rw [probe_local,sum_bracket]
  refine (Bound.sum _ _ (r:=4096) ?_).trans (by linarith only [touches i j])
  intro e _
  have hf : bracket (bracket (F i * F j) (J e)) A =
      ∑ f ∈ touching i j ∪ near he e, bracket (bracket (F i * F j) (J e)) (J f) := by
    rw [sum,bracket_sum]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro f _ h
    rw [Finset.mem_union,not_or] at h
    have hl := probe_far he o h.1
    have hr := far he h.2 (gen_built o _ _) (gen_built o _ _)
    exact sub_eq_zero.mpr ((hl.mul_left hr).sub_left (hr.mul_left hl)).eq
  rw [hf]
  have ht : ((touching i j ∪ near he e).card:ℝ) ≤
      ((touching i j).card:ℝ) + (near he e).card := by exact_mod_cast Finset.card_union_le _ _
  refine (Bound.sum _ _ (r:=256) ?_).trans (by linarith only [ht,touches i j,card_near he e])
  intro f _
  exact (Bound.comm (Bound.comm (probe_bound o i j) (gen_norm o _ _))
    (gen_norm o _ _)).trans_eq (by norm_num)



theorem probe_shift {ψ : Ket (Site L)} {r p : ℝ} (hr : 0 ≤ r) (hn : mass ψ = 1)
    (hs : Sparse ψ p) (hp : 0 ≤ p) (i j : Y) :
    |Flow.obs ψ (-A) (F i * F j) r - (ev ψ (F i * F j)).re| ≤ 256*p*r + 32768*r^2 := by
  have ha : (-A)ᴴ = -(-A) := by simp [sum_gen_adj]
  have hb : ‖bracket (bracket (F i * F j) (-A)) (-A)‖ ≤ 32768 := by
    simp only [Flow.negative_right,Flow.negative_left,neg_neg]
    exact probe_second he o i j
  have hh := Flow.first hn ha _ hb r hr
  rw [Flow.negative_right,Flow.ev_negative,Complex.neg_re] at hh
  have hu := probe_derivative he o hn hs hp i j
  rw [abs_le] at hh hu ⊢
  constructor <;> linarith only [hh,mul_le_mul_of_nonneg_left hu.1 hr,
    mul_le_mul_of_nonneg_left hu.2 hr]
end Exchange
end Hubbard.Electron
