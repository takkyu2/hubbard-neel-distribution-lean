module

public import Hubbard.Canonical

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

variable {G : Lattice X} {o : Ordering X} {ψ : Ket X} {t U e : ℝ} {m : ℤ}

/-- Total spin z in spin-1/2 units, hence integral at even half filling. -/
def Weight (o : Ordering X) (m : ℤ) (ψ : Ket X) :=
  N o true *ᵥ ψ = (size X / 2 + (m:ℂ)) • ψ

theorem Weight.lower (h : Weight o m ψ) : Weight o (m-1) (TotalMinus o *ᵥ ψ) := by
  have he := congrArg (fun A : Operator X => A *ᵥ ψ) (N_minus_up o)
  change (bracket _ _) *ᵥ ψ = (-TotalMinus o) *ᵥ ψ at he
  rw [bracket,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    show N o true *ᵥ ψ = _ from h,Matrix.mulVec_smul,Matrix.neg_mulVec,sub_eq_iff_eq_add] at he
  rw [Weight,he,Int.cast_sub,Int.cast_one]
  module

theorem Weight.raise (h : Weight o m ψ) : Weight o (m+1) (TotalPlus o *ᵥ ψ) := by
  have he := congrArg (fun A : Operator X => A *ᵥ ψ) (N_plus_up o)
  change (bracket _ _) *ᵥ ψ = TotalPlus o *ᵥ ψ at he
  rw [bracket,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    show N o true *ᵥ ψ = _ from h,Matrix.mulVec_smul,sub_eq_iff_eq_add] at he
  rw [Weight,he,Int.cast_add,Int.cast_one]
  module

theorem Weight.down (h : Weight o m ψ) (hh : Half o ψ) :
    N o false *ᵥ ψ = (size X / 2 - (m:ℂ)) • ψ := by
  rw [Half,Matrix.add_mulVec,show N o true *ᵥ ψ = _ from h,add_comm,← eq_sub_iff_add_eq,
    ← sub_smul] at hh
  rw [hh]
  module

theorem Weight.balanced (h : Weight o 0 ψ) (hh : Half o ψ) : Balanced o ψ := by
  have hd := h.down hh
  unfold Weight at h
  intro s
  cases s
  · simpa using hd
  simpa using h

theorem Weight.norm_diff (h : Weight o m ψ) (hh : Half o ψ) :
    mass (TotalMinus o *ᵥ ψ) - mass (TotalPlus o *ᵥ ψ) = 2*(m:ℝ) * mass ψ := by
  have he : (N o true - N o false) *ᵥ ψ = (2*(m:ℂ)) • ψ := by
    rw [Matrix.sub_mulVec,show N o true *ᵥ ψ = _ from h,h.down hh]
    module
  have hm : ev ψ (N o true - N o false) = (2*(m:ℂ)) * (mass ψ:ℂ) := by
    rw [← ev_one,← ev_smul]
    simp only [ev,he,Matrix.smul_mulVec,Matrix.one_mulVec]
  have hm₁ := ev_square ψ (TotalMinus o)
  have hm₂ := ev_square ψ (TotalPlus o)
  rw [adj_TotalMinus] at hm₁
  rw [adj_TotalPlus] at hm₂
  rw [← total_bracket,bracket,ev_sub,hm₁,hm₂] at hm
  apply Complex.ofReal_injective
  push_cast
  exact hm

theorem Weight.down_ne (h : Weight o m ψ) (hh : Half o ψ) (hv : ψ ≠ 0) (hm : 0 < m) :
    TotalMinus o *ᵥ ψ ≠ 0 := by
  have he := h.norm_diff hh
  intro hz
  rw [hz,mass_zero_wave] at he
  have hp : 0 < 2*(m:ℝ) * mass ψ :=
    mul_pos (mul_pos (by norm_num) (by exact_mod_cast hm)) (mass_pos hv)
  linarith [mass_nonneg (TotalPlus o *ᵥ ψ)]

theorem Weight.up_ne (h : Weight o m ψ) (hh : Half o ψ) (hv : ψ ≠ 0) (hm : m < 0) :
    TotalPlus o *ᵥ ψ ≠ 0 := by
  have he := h.norm_diff hh
  intro hz
  rw [hz,mass_zero_wave] at he
  have hp : 2*(m:ℝ) * mass ψ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by exact_mod_cast hm)) (mass_pos hv)
  linarith [mass_nonneg (TotalMinus o *ᵥ ψ)]

theorem range_not_kernel {M : Type} [Fintype M] {A : Op M} {ψ : Wave M}
    (hn : A *ᵥ ψ ≠ 0) : Aᴴ *ᵥ A *ᵥ ψ ≠ 0 := by
  intro he
  have hh := ev_square ψ A
  rw [Matrix.mulVec_mulVec] at he
  have hh' : ev ψ (Aᴴ * A) = 0 := by simp [ev,he]
  rw [hh'] at hh
  exact hn (mass_zero (by exact_mod_cast hh.symm))

theorem At.descend (h : At G o t U e ψ) (hw : Weight o m ψ) (hv : ψ ≠ 0) :
    ∃ φ, At G o t U e φ ∧ Balanced o φ ∧ φ ≠ 0 ∧ (m ≠ 0 → ¬Singlet o φ) := by
  induction m using Int.induction_on generalizing ψ with
  | zero => exact ⟨ψ,h,hw.balanced h.1,hv,fun hn => (hn rfl).elim⟩
  | succ n ih =>
    have hn := hw.down_ne h.1 hv (by omega)
    have hk : Weight o (n:ℤ) (TotalMinus o *ᵥ ψ) := by simpa using hw.lower
    by_cases he : n = 0
    · subst n
      refine ⟨_,h.minus,hk.balanced h.minus.1,hn,fun _ hs => range_not_kernel hn ?_⟩
      rw [adj_TotalMinus]
      exact hs.1
    obtain ⟨φ,hφ,hb,hv',hs⟩ := ih h.minus hk hn
    exact ⟨φ,hφ,hb,hv',fun _ => hs (by omega)⟩
  | pred n ih =>
    have hn := hw.up_ne h.1 hv (by omega)
    have hk : Weight o (-(n:ℤ)) (TotalPlus o *ᵥ ψ) := by simpa using hw.raise
    by_cases he : n = 0
    · subst n
      have hb : Weight o 0 (TotalPlus o *ᵥ ψ) := by simpa using hk
      refine ⟨_,h.plus,hb.balanced h.plus.1,hn,fun _ hs => range_not_kernel hn ?_⟩
      rw [adj_TotalPlus]
      exact hs.2
    obtain ⟨φ,hφ,hb,hv',hs⟩ := ih h.plus hk hn
    exact ⟨φ,hφ,hb,hv',fun _ => hs (by omega)⟩

end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

variable {G : Lattice X} {o : Ordering X} {ψ : Ket X} {t U : ℝ}

omit [Fintype X] in
theorem volume_even {L : ℕ} (he : Even (L+3)) : Even (Fintype.card (Site L)) := by
  simp only [Site,Coord,Fintype.card_prod,ZMod.card]
  exact he.mul_right _

theorem Balanced.smul (h : Balanced o ψ) (z : ℂ) : Balanced o (z • ψ) :=
  fun s => smul_eigen z (h s)

theorem Singlet.cancel {z : ℂ} (hz : z ≠ 0) (h : Singlet o (z • ψ)) : Singlet o ψ := by
  simpa only [Singlet,Matrix.mulVec_smul,smul_eq_zero,hz,false_or] using h

theorem Ground.balanced_component (h : Ground G o t U ψ) (he : Even (Fintype.card X))
    {σ} (hv : ψ σ ≠ 0) :
    ∃ φ, Ground G o t U φ ∧ Balanced o φ ∧
      (count true σ ≠ count false σ → ¬Singlet o φ) := by
  obtain ⟨k,hk⟩ := he
  obtain ⟨ξ,hξ,hξ0,hc⟩ := h.at_energy.support hv
  let m : ℤ := (count true σ:ℤ) - k
  have hw : Weight o m ξ := by
    rw [Weight,hc,size,hk]
    unfold m
    push_cast
    congr 1
    ring
  obtain ⟨η,hη,hb,hη0,hs⟩ := hξ.descend hw hξ0
  obtain ⟨z,hz⟩ := normalize_wave η (mass_pos hη0)
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0,zero_smul,mass_zero_wave] at hz
    exact zero_ne_one hz
  refine ⟨z • η,⟨hz,(hη.smul z).1,fun φ hφ hf => ?_⟩,hb.smul z,fun hd h' => ?_⟩
  · rw [(hη.smul z).energy hz]
    exact h.2.2 φ hφ hf
  have ht := (half_iff _ _).mp h.2.1 σ hv
  unfold total at ht
  exact hs (by unfold m; omega) (h'.cancel hz0)

theorem Ground.has_balanced (h : Ground G o t U ψ) (he : Even (Fintype.card X)) :
    ∃ φ, Ground G o t U φ ∧ Balanced o φ := by
  have hn : ψ ≠ 0 := by
    intro hz
    have hh := h.1
    rw [hz,mass_zero_wave] at hh
    exact zero_ne_one hh
  obtain ⟨σ,hσ⟩ := Function.ne_iff.mp hn
  obtain ⟨φ,hφ,hb,_⟩ := h.balanced_component he hσ
  exact ⟨φ,hφ,hb⟩

theorem balanced_ground_exists (G : Lattice X) (o : Ordering X) (t U : ℝ)
    (he : Even (Fintype.card X)) : ∃ ψ, BalancedGround G o t U ψ := by
  obtain ⟨ψ,hψ⟩ := ground_exists o G t U
  obtain ⟨φ,hφ,hb⟩ := hψ.has_balanced he
  exact ⟨φ,hφ.balanced hb⟩

theorem BalancedGround.ground (h : BalancedGround G o t U ψ) (he : Even (Fintype.card X)) :
    Ground G o t U ψ := by
  obtain ⟨η,hη⟩ := ground_exists o G t U
  obtain ⟨φ,hφ,hb⟩ := hη.has_balanced he
  exact ⟨h.1,((balanced_iff _ _).mp h.2.1).1,fun ξ hξ hf =>
    (h.2.2 φ hφ.1 hb).trans (hφ.2.2 ξ hξ hf)⟩

theorem Ground.singlet_of_balanced (h : Ground G o t U ψ) (he : Even (Fintype.card X))
    (hs : ∀ φ, BalancedGround G o t U φ → Singlet o φ) : Singlet o ψ := by
  have hb : Balanced o ψ := by
    refine (balanced_iff _ _).mpr ⟨h.2.1,?_⟩
    funext σ
    rw [count_action,count_action]
    by_cases hz : ψ σ = 0
    · simp [hz]
    obtain ⟨φ,hφ,hb,hn⟩ := h.balanced_component he hz
    have he' : count true σ = count false σ :=
      by_contra fun hn' => hn hn' (hs _ (hφ.balanced hb))
    rw [he']
  exact hs _ (h.balanced hb)

theorem Ground.shiba_ground (h : Ground G o t U ψ) (he : Even (Fintype.card X)) (hs : Singlet o ψ) :
    Ground G o t (-U) (Electron.shiba G o *ᵥ ψ) ∧ p o (Electron.shiba G o *ᵥ ψ) = 2/3 * q G o ψ :=
  ⟨(h.shiba hs).1.ground he,(h.shiba hs).2⟩

theorem paired_grounds (G : Lattice X) (o : Ordering X) (t U : ℝ) (he : Even (Fintype.card X)) :
    ∃ ψ, Ground G o t U ψ ∧ Balanced o ψ ∧ Ground G o t (-U) (Electron.shiba G o *ᵥ ψ) := by
  obtain ⟨ψ,h⟩ := balanced_ground_exists G o t U he
  exact ⟨ψ,h.ground he,h.2.1,((shiba_balanced_ground_iff G o ψ t U).mpr h).ground he⟩

end Hubbard.Electron
