module

public import Hubbard.SpinGaussian
public import Hubbard.Heisenberg

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY hiding term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard
open XY.Square
namespace Seed
variable {L : ℕ} {ω : State} {F : Finset Cell} {a : ℝ}
  {ψ : Wave (Site L)}

def dot (ω : State) (i j : Cell) := (corr ω i j).re + zz ω i j

def bulk (F : Finset Cell) (ω : State) :=
  (∑ i ∈ F, ∑ j ∈ F, stagger i * stagger j * dot ω i j) / (F.card:ℝ)^2

theorem b_cont (F : Finset Cell) : Continuous (bulk F) := by
  unfold bulk dot zz corr joint
  fun_prop

theorem split (F : Finset Cell) (ω : State) :
    bulk F ω = XY.window (translateGauge ω) F + checkerWindow (translateGauge ω) F := by
  rw [bulk,XY.window,checkerWindow,← add_div]
  congr 1
  simp only [Finset.sum_coe_sort]
  rw [sum_coe_sort F (fun i => ∑ j ∈ F, checkerCorr (translateGauge ω) i j),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [dot,checkerCorr,checked_joint,checked_corr,checked_corr,checked_corr,
    ε_square,ε_square,one_mul,one_mul,zz]
  simp only [ε,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  ring

theorem floor (hF : F.Nonempty) (h : HeisMin ω) : R^2 ≤ bulk F ω := by
  have hm := heis_to_square h
  rw [← sum_rule _ hm,split]
  exact add_le_add (XY.condensate_le hm.1 hF) (bz_window hm.1 _ hF)

theorem average_dot (hn : mass ψ = 1) (i j : Cell) :
    dot (averaged L ψ) i j = (XY.volume L)⁻¹ *
      ∑ x, (ev ψ (Torus.exchange (shiftMap L x i) (shiftMap L x j))).re := by
  have hv := sum_weight L
  rw [sum_const,nsmul_eq_mul] at hv
  simp only [dot,zz,corr,joint,pair,averaged_eq,Torus.exchange_form,relabel_cons,relabel_nil,
    hn,← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum,
    sum_add_distrib,sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul]
  linarith only [hv]

theorem average_energy (hn : mass ψ = 1) :
    heisEnergy (averaged L ψ) = Torus.heisForm ψ / XY.volume L := by
  change (∑ b : Bool, dot (averaged L ψ) 0 (step b)) = _
  simp only [average_dot hn,shiftMap,project_zero,add_zero,Torus.heisForm,Torus.heis,
    ev_sum,Complex.re_sum,← mul_sum]
  rw [sum_comm,div_eq_inv_mul]

theorem fixed_floor (hF : F.Nonempty) (ha : a < R^2) :
    ∃ n : ℕ, ∀ L ≥ n, ∀ χ : Wave (Site L), mass χ = 1 →
      Torus.heisForm χ / XY.volume L ≤ eStar + 1/((n:ℝ)+1) →
      a ≤ bulk F (averaged L χ) := by
  by_contra! hh
  choose l hl χ hn he hb using hh
  have ht := tendsto_atTop_mono hl tendsto_id
  obtain ⟨ω,_,u,hu,hw⟩ := bounded_compact.tendsto_subseq
    (x:=fun n => averaged (l n) (χ n)) (fun n => averaged_bound (hn n))
  have hi : TI ω := averaged_limit (ψ:=fun i => χ (u i)) (ht.comp hu.tendsto_atTop)
    (fun i => hn (u i)) hw
  have hg : HeisMin ω := by
    obtain ⟨η,hη⟩ := heis_exists
    have hh := (min_iff_energy.mp hη).2
    have hq : Tendsto (fun n : ℕ => eStar + 1/((n:ℝ)+1)) atTop (𝓝 eStar) := by
      simpa only [add_zero] using
        ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
          (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)).const_add eStar
    refine ⟨hi,fun ξ hξ => le_trans ?_ (hη.2 ξ hξ)⟩
    rw [hh]
    apply le_of_tendsto_of_tendsto (continuous_heis.continuousAt.tendsto.comp hw)
      (hq.comp hu.tendsto_atTop)
    exact Eventually.of_forall fun i => (average_energy (hn (u i))).trans_le (he (u i))
  exact (not_lt_of_ge ((floor hF hg).trans (le_of_tendsto
    ((b_cont F).continuousAt.tendsto.comp hw) (Eventually.of_forall fun i => (hb (u i)).le)))) ha

theorem uniform_cost (hF : F.Nonempty) (ha : a < R^2) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ ∀ L ≥ N, Even (L+3) → ∀ χ : Wave (Site L),
      mass χ = 1 → δ*(a - bulk F (averaged L χ)) ≤
        4 * (Torus.heisForm χ / XY.volume L - Torus.heisMinimum L) := by
  obtain ⟨n,h⟩ := fixed_floor hF ha
  let d := 1/((n:ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  have hlim : Tendsto (fun j => -Square.boxPressure (1/2) 1 2 j + 1/2) atTop (𝓝 eStar) :=
    (box_pressure_limit (1/2) 1 2).neg.add_const _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually
    (gt_mem_nhds (show eStar < eStar+d/2 by linarith)))
  obtain ⟨K,hK⟩ := bounded_compact.bddAbove_image ((continuous_const (y:=a)).sub (b_cont F)).continuousOn
  let c := |K| + 1
  have hc : 0 < c := by unfold c; positivity
  refine ⟨d/c,max n N,div_pos hd hc,?_⟩
  intro l hl he χ hn
  obtain ⟨_,_,_,hb⟩ := Torus.heis_ground he
  have hp : 0 ≤ Torus.heisForm χ / XY.volume l - Torus.heisMinimum l := by
    have hh := LocalTurn.gradient_excess he hn
    have hv : 0 ≤ Transverse.dirichlet (Electron.squareBox he) (LocalTurn.zmean χ) :=
      sum_nonneg fun _ _ => sq_nonneg _
    rw [sub_nonneg,le_div_iff₀ (XY.volume_pos _)]
    linarith only [hv,hh]
  by_cases hq : Torus.heisForm χ / XY.volume l ≤ eStar+d
  · exact (mul_nonpos_of_nonneg_of_nonpos (div_pos hd hc).le
      (sub_nonpos.mpr (h l (by omega) χ hn hq))).trans (by positivity)
  have hv : a - bulk F (averaged l χ) ≤ c := (show a - bulk F (averaged l χ) ≤ K from
    hK (Set.mem_image_of_mem _ (averaged_bound hn))).trans
      ((le_abs_self K).trans (by unfold c; linarith))
  apply (mul_le_mul_of_nonneg_left hv (div_pos hd hc).le).trans
  rw [div_mul_cancel₀ _ hc.ne',hb]
  linarith only [hN l (by omega),hq,hd]

end Seed
end Hubbard
