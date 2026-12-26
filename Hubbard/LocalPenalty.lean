module

public import Hubbard.BoxLocal

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY hiding term energy
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Exchange Transverse LocalTurn
namespace Seed
variable {L : ℕ} {r p m : ℝ} {he : Even (L+3)}
local notation "Y" => Site L
local notation "Γ" => squareBox he
local notation "ω" => spinOrder Y
variable {A B : Operator (Site L)} {ψ : Ket (Site L)} {S : Finset (Bond L)}

def Nearby (he : Even (L+3)) (A : Operator Y) (m : ℝ) : Prop :=
  A.IsHermitian ∧ ∀ i : Y, ∃ D : Operator Y, D.IsHermitian ∧ ‖D‖ ≤ m ∧
    resetAt (squareBox he) i (A-D) = A-D

def change (he : Even (L+3)) (S : Finset (Bond L)) (r : ℝ) (A : Operator Y) :=
  box he S r 0 0 + ((r^2:ℝ):ℂ) • A

theorem change_adj (he : Even (L+3)) (S : Finset (Bond L)) (r : ℝ)
    (h : A.IsHermitian) : (change he S r A).IsHermitian := by
  apply (network_adj ..).add
  rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,h.eq]

theorem reset_cap (i : Y) (h : A.IsHermitian) (hn : mass ψ = 1) :
    (ev ψ (resetAt Γ i A)).re ≤ ‖A‖ := by
  have ht := peak_pressure h
  have hh := reset_positive Γ i ht.1
  rw [← Complex.coe_smul,map_sub,map_smul,reset_one] at hh
  have hx : 0 ≤ (ev ψ ((pressure A:ℂ) • 1 - resetAt Γ i A)).re := hh.re_dotProduct_nonneg _
  rw [ev_sub,ev_smul,ev_one,hn,Complex.ofReal_one,mul_one,Complex.sub_re,
    Complex.ofReal_re] at hx
  apply (sub_nonneg.mp hx).trans
  obtain ⟨φ,hφ,hp⟩ := ht.attained
  rw [← hp]
  exact (Complex.re_le_norm _).trans (Bound.unit hφ _)

theorem Nearby.fee (hh : Nearby he A m) (hn : mass ψ = 1) (i : Y) :
    (ev ψ (A - resetAt Γ i A)).re ≤ 2 * m := by
  obtain ⟨D,hd,hk,ha⟩ := hh.2 i
  have hc : (ev ψ (resetAt Γ i (-D))).re ≤ m := (reset_cap (he:=he) i hd.neg hn).trans (by simpa)
  rw [map_neg,Flow.ev_negative,Complex.neg_re] at hc
  have hb := (Complex.re_le_norm _).trans ((Bound.unit hn D).trans hk)
  rw [map_sub] at ha
  rw [show A - resetAt Γ i A = D - resetAt Γ i D by
    rw [show resetAt Γ i A = A-D + resetAt Γ i D from sub_eq_iff_eq_add.mp ha];abel,ev_sub,Complex.sub_re]
  linarith only [hb,hc]

theorem Nearby.sparse (hh : Nearby he A m) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hw : Wins (change he S r A) ψ) : Sparse ψ ((m+130)*r) := by
  intro i
  have hrst := reset_peak Γ (peak_pressure (change_adj he S r hh.1)) i hw.1 hw.2
  rw [change,map_add,map_smul,add_sub_add_comm,← smul_sub,LocalTurn.box,reset_network,energyAt] at hrst
  simp only [Pi.zero_apply,Complex.ofReal_zero,zero_smul,add_zero,zero_sub,sub_zero,
    ev_add,Flow.ev_negative,ev_smul,Complex.add_re,Complex.neg_re,
    Complex.re_ofReal_mul] at hrst
  have hk (e : Bond L) (b : Bool) : |onBonds S r e b| ≤ 2*r := by
    unfold onBonds
    split <;> simp [abs_of_nonneg hr] <;> linarith
  have hc := incident_price (four_square he) hw.1 (by norm_num : (0:ℝ)<1) hk i
  rw [Transverse.fee,div_one] at hc
  have hd : (ev ψ (bad i)).re ≤ ((m+130)*r)^2 := by
    rw [mul_pow]
    linarith only [hc,hrst,mul_le_mul_of_nonneg_left (hh.fee hw.1 i) (sq_nonneg r),
      mul_le_mul_of_nonneg_right (show 16384+8*m ≤ (m+130)^2 by nlinarith) (sq_nonneg r)]
  rw [← mass_proj ψ (bad_adj i) (bad_sq i),← Bound.vec_mass] at hd
  exact le_of_sq_le_sq hd (by positivity)

variable {I J : Finset (Site L)}

def WithinSites (I : Finset Y) (A : Operator Y) :=
  ∀ {J : Finset Y} {B : Operator Y}, Disjoint I J → Support.In ω J B → Commute B A

theorem WithinSites.mono (h : WithinSites I A) (hi : I ⊆ J) :
    WithinSites J A := fun {_ _} d b => h (d.mono_left hi) b

theorem WithinSites.add (h : WithinSites I A) (k : WithinSites I B) :
    WithinSites I (A+B) := fun {_ _} d b => (h d b).add_right (k d b)

theorem WithinSites.scale (h : WithinSites I A) (c : ℂ) :
    WithinSites I (c • A) := fun {_ _} d b => (h d b).smul_right c

theorem WithinSites.reset (h : WithinSites I A) {i : Y} (hi : i ∉ I) :
    resetAt Γ i A = A :=
  reset_far Γ (fun _ hB => h (disjoint_singleton_right.mpr hi) hB)

variable {ι : Type} {F : Finset ι} {D : ι → Finset (Site L)}
  {W : ι → Operator (Site L)}

theorem within_sum (h : ∀ j ∈ F, WithinSites I (W j)) : WithinSites I (∑ j ∈ F, W j) :=
  fun {_ _} d b => Commute.sum_right _ _ _ (fun j hj => h j hj d b)

theorem all_nearby (hm : 0 ≤ m) (hd : (F : Set ι).PairwiseDisjoint D)
    (hW : ∀ j ∈ F, (W j).IsHermitian ∧ ‖W j‖ ≤ m ∧ WithinSites (D j) (W j)) :
    Nearby he (∑ j ∈ F, W j) m := by
  refine ⟨?_,?_⟩
  · rw [Matrix.IsHermitian,Matrix.conjTranspose_sum]
    exact sum_congr rfl fun j hj => (hW j hj).1.eq
  intro i
  by_cases hi : ∃ j ∈ F, i ∈ D j
  · obtain ⟨j,hj,hij⟩ := hi
    refine ⟨W j,(hW j hj).1,(hW j hj).2.1,?_⟩
    rw [← sum_erase_eq_sub hj,map_sum]
    apply sum_congr rfl
    intro k hk
    obtain ⟨hne,hk⟩ := mem_erase.mp hk
    exact WithinSites.reset (hW k hk).2.2 fun h => disjoint_left.mp (hd hk hj hne) h hij
  refine ⟨0,by simp [Matrix.IsHermitian],by simpa using hm,?_⟩
  rw [sub_zero,map_sum]
  exact sum_congr rfl fun j hj => WithinSites.reset (hW j hj).2.2 fun h => hi ⟨j,hj,h⟩

end Seed
end Hubbard
