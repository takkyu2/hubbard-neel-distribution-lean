module

public import Hubbard.InteriorPressure

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Charge Electron.Exchange Transverse
namespace LocalTurn
variable {L : ℕ} (he : Even (L+3))
local notation "Γ" => squareBox he
local notation "Y" => Site L
local notation "ω" => spinOrder Y
variable {ψ : Ket (Site L)} {p r : ℝ} {C S : Finset (Bond L)}

variable {v a : Site L → ℝ} {m d : ℝ}

variable {X : Type} [Fintype X] {f : X ↪ Site L} {V : Operator (Site L)}

def spinBox (S : Finset (Bond L)) (r : ℝ) (v : Y → ℝ) :=
  (∑ i, (v i:ℂ) • fieldZ i) +
    ((r^2:ℝ):ℂ) • ∑ e ∈ S, exchange2 e.1 (tip Γ e)

theorem spinBox_adj (S : Finset (Bond L)) (r : ℝ) (v : Y → ℝ) :
    (spinBox he S r v).IsHermitian := by
  simp only [Matrix.IsHermitian,spinBox,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum,Complex.star_def,Complex.conj_ofReal,fieldZ_adj,exchange2_adj]

theorem contact_full (S : Finset (Bond L)) : contact he S Finset.univ = S := by
  simp [contact,Support.touch]

theorem full_core (hV : Decode Γ ω V) (S : Finset (Bond L)) (r : ℝ) (v : Y → ℝ) :
    core he S Finset.univ r v = play (innerMap (Function.Embedding.refl Y)) V (spinBox he S r v) := by
  simp only [core,insideZ,contact_full,spinBox,cap,Finset.mem_univ,ite_true,
    play_add,play_sum,play_smul,play_field he hV,play_exchange he hV,Function.Embedding.refl_apply,
    term]

theorem full_guard (S : Finset (Bond L)) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hv : ∀ i, |v i| ≤ m*r^2) : Guarded he S Finset.univ r m 0 v 0 := by
  refine ⟨hr,hm,le_rfl,fun i => ?_,fun _ => le_rfl,fun _ _ => rfl,?_⟩
  · simpa only [Pi.zero_apply,abs_zero,add_zero] using hv i
  intro e _
  exact ⟨fun h => (h (Finset.mem_univ _)).elim,fun h => (h (Finset.mem_univ _)).elim⟩

theorem full_cost (S : Finset (Bond L)) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hv : ∀ i, |v i| ≤ m*r^2) :
    |pressure (box he S r v 0) - (pressure (-penalty L) + best (spinBox he S r v))| ≤
      chargeCost S.card (Fintype.card Y) m*r^3 := by
  obtain ⟨V,hV⟩ := decode Γ ω
  have ht := (full_guard he S hr hm hv).of_play hV
    (f:=Function.Embedding.refl Y) (fun _ => Finset.mem_univ _)
    (spinBox_adj he S r v) (full_core he hV S r v)
  have hb : bath he S Finset.univ r v 0 = -penalty L := by
    rw [bath,box_form,contact_full,Finset.sdiff_self]
    simp [part,source,awayField]
  simpa only [hb,tolerance,contact_full,Finset.card_univ,mul_zero,zero_mul,add_zero] using ht

include he in
theorem no_bath : pressure (-penalty L) = 0 := by
  obtain ⟨φ,hw⟩ := wins_box he ∅ 0 0 0
  have hb (i : Y) : (ev φ (bad i)).re = 0 := by
    have ht := box_local he le_rfl hw i
    simp only [Pi.zero_apply,zero_mul,add_zero,abs_zero] at ht
    linarith only [ht,proj_nn φ (bad_adj i) (bad_sq i)]
  have heq : box he ∅ 0 0 0 = -penalty L := by rw [box_form];simp [part,source]
  have hs := hw.2
  rw [heq] at hs
  rw [← hs,Flow.ev_negative,Complex.neg_re,penalty,Charge.count,ev_smul,Complex.re_ofReal_mul,
    ev_sum,Complex.re_sum]
  simp [hb]

theorem best_scale {T : Op X} (h : T.IsHermitian) (hr : 0 ≤ r) :
    best ((r:ℂ) • T) = r * best T := by
  have ha : ((r:ℂ) • T).IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,h.eq]
  have ht := highest_best h
  apply (highest_best ha).unique
  constructor
  · intro φ
    rw [ev_smul,Complex.re_ofReal_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht.1 φ) hr
  obtain ⟨ξ,hn,he⟩ := ht.2
  exact ⟨ξ,hn,by rw [Matrix.smul_mulVec,he,smul_smul,Complex.ofReal_mul]⟩

def scaled {M : Type} (r : ℝ) (v : M → ℝ) (i : M) := r^2 * v i

theorem scale_spin (S : Finset (Bond L)) (r : ℝ) (v : Y → ℝ) :
    spinBox he S r (scaled r v) = ((r^2:ℝ):ℂ) • spinBox he S 1 v := by
  simp only [spinBox,scaled,Complex.ofReal_mul,one_pow,Complex.ofReal_one,one_smul,
    smul_add,Finset.smul_sum,smul_smul]

theorem full_rotate (S : Finset (Bond L)) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hv : ∀ i, |v i| ≤ m) :
    |pressure (box he S r (scaled r v) 0) - r^2 * best (spinBox he S 1 v)| ≤
      chargeCost S.card (Fintype.card Y) m*r^3 := by
  have h (i : Y) : |scaled r v i| ≤ m*r^2 := by
    rw [scaled,abs_mul,abs_of_nonneg (sq_nonneg r),mul_comm]
    exact mul_le_mul_of_nonneg_right (hv i) (sq_nonneg r)
  have hh := full_cost he S hr hm h
  rwa [no_bath he,zero_add,scale_spin,best_scale (spinBox_adj he ..) (sq_nonneg _)] at hh

def refExcess (v w : Y → ℝ) :=
  best (spinBox he Finset.univ 1 v) - best (spinBox he Finset.univ 1 w)

def refCost (L : ℕ) (m : ℝ) :=
  2 * chargeCost (Fintype.card (Bond L)) (Fintype.card (Site L)) m

theorem ref_change {w : Y → ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hv : ∀ i, |v i| ≤ m) (hw : ∀ i, |w i| ≤ m) :
    |Transverse.variation Γ r 1 (scaled r v) (scaled r w) 0 -
        r^2 * refExcess he v w| ≤ refCost L m * r^3 := by
  have h := full_rotate he Finset.univ hr hm hv
  have k := full_rotate he Finset.univ hr hm hw
  rw [box_uniform,Finset.card_univ,abs_le] at h k
  rw [Transverse.variation,refExcess,refCost,abs_le]
  constructor <;> linarith only [h,k]

end LocalTurn
end Hubbard
