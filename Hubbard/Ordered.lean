module

public import Hubbard.Polarization
public import Hubbard.OperatorNorm
public import XY.Clustering

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard
namespace Mixed
open Electron Fermion

abbrev V3 := ℝ × ℝ × ℝ
def weight (a : V3) := |a.1| + |a.2.1| + |a.2.2|
theorem weight_nn (a : V3) : 0 ≤ weight a := by unfold weight; positivity

variable {X : Type} [Fintype X] (o : Ordering X)

def localSpin (i : X) (a : V3) :=
  (a.1:ℂ) • sx o i + (a.2.1:ℂ) • sy o i + (a.2.2:ℂ) • sz o i

theorem scale_bound {A : Operator X} {z : ℂ} {a r : ℝ} (hz : ‖z‖ = a) (ha : ‖A‖ ≤ r) :
    ‖z • A‖ ≤ a * r := by
  rw [norm_smul,hz]
  exact mul_le_mul_of_nonneg_left ha (hz ▸ norm_nonneg _)

theorem local_bound (i : X) (a : V3) : ‖localSpin o i a‖ ≤ weight a := by
  have hp : ‖plus o i‖ ≤ 1 := Bound.bil ..
  have hm : ‖minus o i‖ ≤ 1 := Bound.bil ..
  have hn (s : Bool) : ‖n o i s‖ ≤ 1 := Bound.bil ..
  have hx : ‖sx o i‖ ≤ 1 :=
    (scale_bound rfl (Bound.add hp hm)).trans_eq (by norm_num)
  have hy : ‖sy o i‖ ≤ 1 :=
    (scale_bound rfl (Bound.sub hp hm)).trans_eq (by norm_num)
  have hz : ‖sz o i‖ ≤ 1 :=
    (scale_bound rfl (Bound.sub (hn true) (hn false))).trans_eq (by norm_num)
  have he (r : ℝ) : ‖(r:ℂ)‖ = |r| := by simp
  exact (Bound.add (Bound.add (scale_bound (he _) hx) (scale_bound (he _) hy))
    (scale_bound (he _) hz)).trans_eq (by simp [weight])

theorem commute_local {i j : X} (h : i ≠ j) (a b : V3) :
    Commute (localSpin o i a) (localSpin o j b) := by
  have hb (s t u v : Bool) : Commute (bilinear o i s i t) (bilinear o j u j v) := by
    apply sub_eq_zero.mp
    change bracket _ _ = _
    simp [bilinear,create,destroy,bracket_E_E,h]
  have hc (k : X) (v : V3) (T : Operator X)
      (hT : ∀ s t, Commute (bilinear o k s k t) T) : Commute (localSpin o k v) T := by
    have hx : Commute (sx o k) T := ((hT true false).add_left (hT false true)).smul_left _
    have hy : Commute (sy o k) T := ((hT true false).sub_left (hT false true)).smul_left _
    have hz : Commute (sz o k) T := ((hT true true).sub_left (hT false false)).smul_left _
    exact ((hx.smul_left _).add_left (hy.smul_left _)).add_left (hz.smul_left _)
  exact hc i a _ (fun s t => (hc j b _ (fun u v => (hb s t u v).symm)).symm)

end Mixed
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard
namespace Mixed
open Electron Fermion
variable {X : Type} [Fintype X] [Nonempty X] (G : Electron.Lattice X) (o : Ordering X)

omit [Nonempty X] in
theorem local_form (a : V3) : along G o a = staggered G (fun i => localSpin o i a) := by
  simp only [localSpin,stag_add,stag_smul,along,Mx,My,Mz]

theorem average_bound (A : X → Operator X) {r : ℝ} (h : ∀ i, ‖A i‖ ≤ r) :
    ‖average A‖ ≤ r := by
  have he : ‖(size X)⁻¹‖ = (Fintype.card X : ℝ)⁻¹ := by simp [size]
  refine (scale_bound he (Bound.sum _ _ (fun i _ => h i))).trans_eq ?_
  rw [Finset.card_univ,inv_mul_cancel_left₀ (by positivity : (Fintype.card X:ℝ) ≠ 0)]

theorem norm_along (a : V3) : ‖along G o a‖ ≤ weight a := by
  rw [local_form,staggered]
  apply average_bound
  intro i
  have he : ‖(G.sign i:ℂ)‖ = 1 := by
    rcases mul_self_eq_one_iff.mp (G.unit i) with hh|hh <;> simp [hh]
  exact (scale_bound he (local_bound o i a)).trans_eq (one_mul _)

omit [Nonempty X] in
theorem commutator (a b : V3) :
    bracket (along G o a) (along G o b) = (size X)⁻¹ •
      average (fun i => bracket (localSpin o i a) (localSpin o i b)) := by
  have hl (A B : Operator X) (z : ℂ) : bracket (z • A) B = z • bracket A B := by
    rw [bracket,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,bracket]
  rw [local_form,local_form]
  simp only [staggered,Electron.average,hl,bracket_smul,sum_bracket,bracket_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [smul_smul,← Complex.ofReal_mul,G.unit,Complex.ofReal_one,one_smul]
  intro j _ hj
  simp [bracket,(commute_local o hj a b).eq]

theorem norm_commutator (a b : V3) :
    ‖bracket (along G o a) (along G o b)‖ ≤
      (Fintype.card X : ℝ)⁻¹ * (2 * weight a * weight b) := by
  rw [commutator]
  exact scale_bound (by simp [size]) (average_bound _
    (fun i => Bound.comm (local_bound o i a) (local_bound o i b)))

end Mixed
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard
namespace Mixed
open Electron Fermion

def ordered (s : Sample) (w : List V3) : Operator s.sites :=
  (w.map s.A).prod

def cost (w : List V3) : ℝ := (w.map weight).prod

theorem nil (s : Sample) : ordered s [] = 1 := rfl
theorem cons (s : Sample) (a : V3) (w : List V3) :
    ordered s (a::w) = s.A a * ordered s w := rfl

theorem prod_bound (s : Sample) (w : List V3) : ‖ordered s w‖ ≤ cost w := by
  induction w with
  | nil => simp [nil,cost]
  | cons a w ih => exact Bound.mul (norm_along s.G s.o a) ih

theorem perm_bound {w u : List V3} (h : w.Perm u) :
    ∃ c : ℝ, ∀ s : Sample, ‖ordered s w - ordered s u‖ ≤ (XY.volume s.L)⁻¹ * c := by
  induction h with
  | nil => exact ⟨0,fun s => by simp⟩
  | cons a h ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨weight a * c,fun s => ?_⟩
    rw [cons,cons,← mul_sub]
    exact (Bound.mul (norm_along s.G s.o a) (hc s)).trans_eq (by ring)
  | swap a b w =>
    refine ⟨2 * weight b * weight a * cost w,fun s => ?_⟩
    rw [cons,cons,cons,cons,← mul_assoc,← mul_assoc,← sub_mul]
    exact (Bound.mul (norm_commutator s.G s.o b a) (prod_bound s w)).trans_eq (by
      rw [mul_assoc]
      rfl)
  | trans _ _ ih ik =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd⟩ := ik
    refine ⟨c+d,fun s => ?_⟩
    rw [mul_add]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hc s) (hd s))

end Mixed
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard
namespace Mixed
open Electron Fermion

def quantum (s : Sample) (w : List V3) : ℂ := ev s.v (ordered s w)

theorem commute_limit {s : ℕ → Sample} (hs : Strong s) {w v : List V3} (h : w.Perm v) :
    Tendsto (fun n => quantum (s n) w - quantum (s n) v) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := perm_bound h
  have hv : Tendsto (fun n => XY.volume (s n).L) atTop atTop := by
    exact XY.volume_atTop.comp hs.volume
  apply squeeze_zero_norm (a := fun n => (XY.volume (s n).L)⁻¹ * c)
  · intro n
    rw [quantum,quantum,← ev_sub]
    exact (Bound.unit (s n).gs.1 _).trans (hc _)
  simpa using (tendsto_inv_atTop_zero.comp hv).mul_const c

theorem along_linear (s : Sample) (a b : V3) (r : ℝ) :
    s.A (a+r • b) = s.A a + (r:ℂ) • s.A b := by
  simp only [Sample.A,along,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,add_smul,smul_add,smul_smul]
  abel

theorem quantum_linear (s : Sample) (a b : V3) (r : ℝ) (w : List V3) :
    quantum s ((a+r • b)::w) = quantum s (a::w) + r • quantum s (b::w) := by
  simp only [quantum,cons,along_linear,add_mul,Matrix.smul_mul,ev_add,ev_smul,Complex.real_smul]

theorem identical (s : Sample) (k : ℕ) (a : V3) :
    quantum s (List.replicate k a) = ev s.v (s.A a ^ k) := by
  simp [quantum,ordered]

end Mixed
end Hubbard
