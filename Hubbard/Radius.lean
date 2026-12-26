module

public import Hubbard.Gauge

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

theorem transverse_bound {ω : State} (h : TI ω) : transverse ω ≤ 1 := by
  let c := Real.sqrt (1/2)
  have hc : c^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hs : c^2+c^2 = 1 := by linarith
  have he := (rho_range (h.spin hs).1).2
  rw [spin_number h.1 hs,← sq,hc] at he
  rw [transverse_eq h.1]
  linarith

theorem radius_bound : R ≤ 1/2 := by
  obtain ⟨ω,h,he,_⟩ := M_attained (1/2) 1 2
  rw [R,← he]
  exact div_le_div_of_nonneg_right (transverse_bound h.1.1) (by norm_num)

def SumRule : Prop := ∀ ω, Square.Minimizes (1/2) 1 2 ω → condensate ω + bz ω = R^2

theorem radius_identity (hs : SumRule) {ω : State} (h : HeisMin ω) (hi : Isotropic ω) :
    bz ω = R^2 / 3 := by
  have he := heis_to_square h
  rw [even_fixed (hi.azimuth (-1) (by simp))] at he
  have hv := hs _ he
  rw [condensate_factor h.1 hi,gauge_bz] at hv
  linarith

theorem weights_singleton_of (hs : SumRule) (hne : ∃ ω, SymMin ω) :
    weights = {R^2 / 3} := by
  ext r
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨ω,μ,h,hm,rfl⟩
    exact ((spin_spectrum h.ti h.iso).2 _ hm).2.trans (radius_identity hs h.min h.iso)
  rintro rfl
  obtain ⟨ω,h⟩ := hne
  obtain ⟨μ,hm⟩ := (spin_spectrum h.ti h.iso).1
  exact ⟨ω,μ,h,hm,((radius_identity hs h.min h.iso).symm.trans
    ((spin_spectrum h.ti h.iso).2 _ hm).2.symm)⟩

end Hubbard
