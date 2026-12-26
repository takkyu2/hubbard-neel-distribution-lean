module

public import Hubbard.Gauge
public import Hubbard.Purity

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

variable {ω η : State}

theorem continuous_heis : Continuous heisEnergy := by
  unfold heisEnergy zz corr joint
  fun_prop

theorem heis_compact : IsCompact {ω | HeisMin ω} := by
  simp only [min_iff_energy]
  exact Square.ti_compact.inter_right (isClosed_eq continuous_heis continuous_const)

theorem heis_mid (ω η : State) :
    heisEnergy (midpoint ℝ ω η) = (heisEnergy ω + heisEnergy η)/2 := by
  simp only [heisEnergy,Fintype.sum_bool,zz,joint,corr,midpoint_apply,Complex.div_ofNat_re,Complex.add_re]
  ring

theorem HeisMin.mid (h : HeisMin ω) (k : HeisMin η) : HeisMin (midpoint ℝ ω η) := by
  apply min_iff_energy.mpr
  refine ⟨midpoint_ti h.1 k.1,?_⟩
  rw [heis_mid,(min_iff_energy.mp h).2,(min_iff_energy.mp k).2,add_self_div_two]

theorem HeisMin.phase_min (h : HeisMin ω) {z : ℂ} (hz : ‖z‖ = 1) : HeisMin (phase z ω) := by
  apply min_iff_energy.mpr
  refine ⟨phase_ti h.1 hz,?_⟩
  rw [← (min_iff_energy.mp h).2]
  have hc (x y : Cell) : corr (phase z ω) x y = corr ω x y := phase_neutral hz _ _ (by simp [charge])
  have hj (x y : Cell) : joint (phase z ω) x y = joint ω x y :=
    congrArg Complex.re (phase_neutral hz _ [(x,true),(x,false),(y,true),(y,false)] (by simp [charge]))
  simp only [heisEnergy,zz,hc,hj]

theorem cont_spin (a b : ℝ) (w : Word Cell) : Continuous fun ω : State => spin a b ω w := by
  induction w with
  | nil => exact continuous_apply _
  | cons p w ih =>
    obtain ⟨i,c⟩ := p
    have he (v : Word Cell) : Continuous fun ω : State => spin a b (prependWord v ω) w := by
      apply ih.comp
      exact continuous_pi fun _ => continuous_apply _
    simp only [spin]
    exact ((continuous_const.mul (he _)).sub (continuous_const.mul (he _))).add
      (continuous_const.mul (ih.sub (continuous_const.mul (he _))))

def fixed (w : Word Cell) : Set State :=
  {ω | (∀ z : ℂ, ‖z‖ = 1 → phase z ω w = ω w) ∧
    (∀ a b : ℝ, a^2+b^2 = 1 → spin a b ω w = ω w)}

theorem closed_fixed (w) : IsClosed (fixed w) := by
  simp only [fixed,Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_eq (continuous_const.mul (continuous_apply w)) (continuous_apply w)
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (cont_spin a b w) (continuous_apply w)

def SpinStable : Prop :=
  ∀ ω, HeisMin ω → ∀ (a b : ℝ), a^2+b^2 = 1 → HeisMin (spin a b ω)

theorem fixed_patch (hs : SpinStable) (F : Finset Cell) :
    ∃ ω, HeisMin ω ∧ ∀ w, sites w ⊆ F → ω ∈ fixed w := by
  let f := inPatch F
  have hc : Continuous fun η : State => Patch.purity (pull f η) :=
    Patch.continuous_purity.comp (continuous_pi fun _ => continuous_apply _)
  obtain ⟨ω,ho,hp⟩ := heis_compact.exists_isMinOn heis_exists hc.continuousOn
  have he {η : State} (hη : HeisMin η) (h : Patch.purity (pull f η) = Patch.purity (pull f ω)) :
      pull f ω = pull f η :=
    Patch.minimum_unique (ho.1.1.valid.rep f) (hη.1.1.valid.rep f) h
      (r := pull f (midpoint ℝ ω η)) (fun _ => midpoint_apply _ _ _) (hp (HeisMin.mid ho hη))
  refine ⟨ω,ho,fun w hw => ?_⟩
  obtain ⟨v,rfl⟩ := local_word hw
  constructor
  · intro z hz
    apply Eq.symm
    apply congrFun (he (HeisMin.phase_min ho hz) _) v
    rw [phase,rotate_pull]
    exact Patch.phase_purity _ hz
  intro a b hab
  apply Eq.symm
  apply congrFun (he (hs ω ho a b hab) _) v
  rw [show pull f (spin a b ω) = spin a b (pull f ω) from funext (spin_relabel a b ω f)]
  exact Patch.spin_purity (ho.1.1.valid.rep f) hab

theorem isotropic_min_exists (hs : SpinStable) : ∃ ω, HeisMin ω ∧ Isotropic ω := by
  have hne (u : Finset (Word Cell)) :
      ({ω | HeisMin ω} ∩ ⋂ w ∈ u, fixed w).Nonempty := by
    obtain ⟨ω,ho,hw⟩ := fixed_patch hs (u.biUnion sites)
    exact ⟨ω,ho,Set.mem_iInter₂.mpr fun w h => hw w (Finset.subset_biUnion_of_mem sites h)⟩
  obtain ⟨ω,ho,hw⟩ := heis_compact.inter_iInter_nonempty fixed closed_fixed hne
  exact ⟨ω,ho,⟨fun z hz => funext fun w => (Set.mem_iInter.mp hw w).1 z hz,
    fun a b h => funext fun w => (Set.mem_iInter.mp hw w).2 a b h⟩⟩

end Hubbard
