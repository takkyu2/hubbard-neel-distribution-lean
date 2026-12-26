module

public import Hubbard.Source
public import Hubbard.Probe

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

namespace Infrared

structure Meter (M J : Type) where
  out : Config M → J → ℝ
  ok : ∀ σ, Probe.Valid (out σ)

namespace Meter

variable {M J : Type} [Fintype M] [Fintype J]
variable (P : Meter M J) (ψ : Wave M)

def wave (η : J → Bool) : Wave M := fun σ => (Probe.amp (P.out σ) η : ℂ) * ψ σ

theorem val_mixed (f : (J → Bool) → Config M → ℝ) :
    ∑ η, val (P.wave ψ η) (f η) =
    val ψ (fun σ => ∑ η, Probe.amp (P.out σ) η ^2 * f η σ) := by
  simp only [val,wave,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun η _ => by ring

theorem preserve (f : Config M → ℝ) : ∑ η, val (P.wave ψ η) f = val ψ f := by
  simpa only [← Finset.sum_mul,Probe.amp_total (P.ok _),one_mul] using
    P.val_mixed ψ (fun _ => f)

theorem weight : ∑ η, mass (P.wave ψ η) = mass ψ := by
  simpa only [val,mul_one,mass] using P.preserve ψ (fun _ => 1)

omit [Fintype M] in
theorem factor (σ τ : Config M) (η : J → Bool) :
    (conj (P.wave ψ η σ) * P.wave ψ η τ).re =
      Probe.amp (P.out σ) η * Probe.amp (P.out τ) η * (conj (ψ σ)*ψ τ).re := by
  rw [← Complex.re_ofReal_mul]
  simp only [wave,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  congr 1
  ring

theorem preserve_pair (i : M) :
    ∑ η, pair (pureMoments (P.wave ψ η)) i i = pair (pureMoments ψ) i i := by
  simpa only [number_pair,val,mul_ite,mul_one,mul_zero] using
    P.preserve ψ (fun σ => if σ i then 1 else 0)

theorem preserve_joint (i j : M) :
    ∑ η, joint (pureMoments (P.wave ψ η)) i j = joint (pureMoments ψ) i j := by
  have h (v : Wave M) :
      joint (pureMoments v) i j = val v (fun σ => if σ i ∧ σ j then 1 else 0) := by
    rw [joint_pure,ev,Complex.re_sum,val]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Matrix.mulVec_mulVec,number_action,number_action]
    split_ifs <;> simp_all [Complex.conj_mul', ← Complex.ofReal_pow]
  simp_rw [h]
  apply preserve

variable [DecidableEq M]

def Change (d : ℝ) : Prop := ∀ (σ : Config M) (i j : M),
  ∑ k, (P.out σ k - P.out (σ ∘ Equiv.swap i j) k)^2 ≤ d

omit [Fintype M] in
theorem product {d : ℝ} (hd : P.Change d) (σ : Config M) (i j : M) :
    let τ := σ ∘ Equiv.swap i j
    ∑ η, (conj (P.wave ψ η σ) * P.wave ψ η τ).re ≤
      (conj (ψ σ)*ψ τ).re + d*((‖ψ σ‖^2 + ‖ψ τ‖^2)/2) := by
  intro τ
  have hh := (Probe.close (P.ok σ) (P.ok τ)).trans (hd σ i j)
  have he := Complex.abs_re_le_norm (conj (ψ σ)*ψ τ)
  rw [norm_mul,Complex.norm_conj] at he
  have he' := he.trans (show ‖ψ σ‖*‖ψ τ‖ ≤ (‖ψ σ‖^2+‖ψ τ‖^2)/2 by
    linarith only [sq_nonneg (‖ψ σ‖-‖ψ τ‖)])
  have hp := mul_le_mul hh he' (abs_nonneg _) ((abs_nonneg _).trans hh)
  rw [← abs_mul] at hp
  simp only [factor,← Finset.sum_mul]
  linarith only [(le_abs_self _).trans hp]

theorem hop_cost {d : ℝ} (hd : P.Change d) {i j : M} (hi : i ≠ j) :
    ∑ η, pair (pureMoments (P.wave ψ η)) i j ≤ pair (pureMoments ψ) i j + d*mass ψ := by
  let g (σ : Config M) := σ ∘ Equiv.swap i j
  have hx : ∑ σ, ‖ψ (g σ)‖^2 = mass ψ := by
    exact Equiv.sum_comp ((Equiv.swap i j).arrowCongr (Equiv.refl Bool))
        (fun σ : Config M => ‖ψ σ‖^2)
  have he (σ : Config M) :
      ∑ η, (conj (P.wave ψ η σ) * ((hop i j *ᵥ P.wave ψ η) σ)).re ≤
        (conj (ψ σ) * ((hop i j *ᵥ ψ) σ)).re + d * ((‖ψ σ‖^2+‖ψ (g σ)‖^2)/2) := by
    simp only [hop_action hi]
    split
    · exact P.product ψ hd σ i j
    have hn : 0 ≤ d := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hd σ i j)
    simp only [mul_zero,Complex.zero_re,Finset.sum_const_zero,zero_add]
    positivity
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun σ _ => he σ
  rw [Finset.sum_comm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_add_distrib,hx,show ∑ σ, ‖ψ σ‖^2 = mass ψ from rfl,add_self_div_two] at hh
  simp only [pair_pure,ev,Complex.re_sum]
  exact hh

theorem bond_cost {d : ℝ} (hd : P.Change d) {i j : M} (hi : i ≠ j) :
    ∑ η, (ev (P.wave ψ η) (Torus.exchange i j)).re ≤
      (ev ψ (Torus.exchange i j)).re + d*mass ψ := by
  simp only [Torus.exchange_form,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_div,P.preserve_joint,P.preserve_pair,P.weight]
  linarith only [P.hop_cost ψ hd hi]

variable {L : ℕ}

theorem energy_cost (Q : Meter (Site L) J) (φ : Wave (Site L)) {d : ℝ} (hd : Q.Change d) :
    ∑ η, excess (Q.wave φ η) ≤ excess φ + 2 * XY.volume L * d * mass φ := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun a _ => Q.bond_cost φ hd (neighbor_ne L i a)
  have he : ∑ η, Torus.heisForm (Q.wave φ η) ≤
      Torus.heisForm φ + 2 * XY.volume L * d * mass φ := by
    simp only [Torus.heisForm,Torus.heis,ev_sum,Complex.re_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ,nsmul_eq_mul,
      Fintype.card_bool,Nat.cast_ofNat] at h
    simp_rw [Finset.sum_comm (s:=Finset.univ (α:=J → Bool)) (t:=Finset.univ (α:=Bool))]
    unfold XY.volume
    linarith only [h]
  simp only [excess,Finset.sum_sub_distrib,← Finset.mul_sum,Q.weight]
  linarith only [he]


variable (Q : Meter (Site L) J) (φ : Wave (Site L))

theorem weighted (f : (J → Bool) → ℝ) :
    ∑ η, mass (Q.wave φ η) * f η =
      val φ (fun σ => ∑ η, Probe.amp (Q.out σ) η ^2 * f η) := by
  simpa only [mass,val,← Finset.sum_mul] using Q.val_mixed φ (fun η _ => f η)

theorem readout (he : Even (L+3)) (a : Bool) {d c : ℝ} (hd : Q.Change d)
    (b : (J → Bool) → Site L → ℝ) (A : Config (Site L) → Site L → ℝ)
    (hm : ∀ σ i, ∑ η, Probe.amp (Q.out σ) η ^2 * b η i = A σ i)
    (hc : ∀ σ i, ∑ η, Probe.amp (Q.out σ) η ^2 * (b η i)^2 ≤ c) :
    val φ (fun σ => diff a (A σ) σ) ≤ excess φ + XY.volume L * (2*d+c/2) * mass φ := by
  have hf (σ) : ∑ η, Probe.amp (Q.out σ) η ^2 * diff a (b η) σ =
      diff a (A σ) σ := by
    simp only [diff,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hm]
  have hg (σ) : ∑ η, Probe.amp (Q.out σ) η ^2 * ((∑ i, (b η i)^2)/2) ≤
      XY.volume L * c/2 := by
    simp only [← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact div_le_div_of_nonneg_right ((Finset.sum_le_sum (fun i _ => hc σ i)).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];rfl)) (by norm_num)
  have hh : ∑ η, mass (Q.wave φ η) * ((∑ i, (b η i)^2)/2) ≤
      mass φ * (XY.volume L * c/2) := by
    rw [weighted,mass,val,Finset.sum_mul]
    exact Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hg σ) (sq_nonneg _)
  have ha := Finset.sum_le_sum (s:=Finset.univ) fun η _ =>
    source he a (b η) (Q.wave φ η)
  rw [val_mixed,Finset.sum_add_distrib] at ha
  simp only [hf] at ha
  linarith only [ha,Q.energy_cost φ hd,hh]

end Meter
end Infrared
end Hubbard
