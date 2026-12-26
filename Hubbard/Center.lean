module

public import Hubbard.Grand

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


open scoped ComplexOrder

variable {G : Lattice X} {o : Ordering X} {t u e : ℝ} {ψ : Ket X}

theorem legs_slice (h : legs G o t u *ᵥ ψ = (e:ℂ) • ψ) (s : Bool) (m : ℕ) :
    legs G o t u *ᵥ (slice (count s) m *ᵥ ψ) = (e:ℂ) • (slice (count s) m *ᵥ ψ) := by
  apply comm_eigen _ h
  symm
  apply slice_comm
  rw [← N_diag]
  exact ((N_H ..).add_right (((N_comm o s true).add_right (N_comm o s false)).smul_right _)).symm

theorem legs_equal {A : Op X} (hs : A.PosSemidef) (hn : A ≠ 0)
    (h : legs G o t u *ᵥ ket A = (e:ℂ) • ket A) :
    ∃ φ : Ket X, φ ≠ 0 ∧ N o true *ᵥ φ = N o false *ᵥ φ ∧
      legs G o t u *ᵥ φ = (e:ℂ) • φ := by
  have hi : ∃ i, A i i ≠ 0 := by
    by_contra! hz
    apply hn
    rw [← hs.trace_eq_zero_iff,Matrix.trace]
    exact Finset.sum_eq_zero fun i _ => hz i
  obtain ⟨i,hi⟩ := hi
  let m := number i
  let φ := slice (count true) m *ᵥ (slice (count false) m *ᵥ ket A)
  have he (s : Bool) : count s (duo i i) = m := by cases s <;> rfl
  refine ⟨φ,?_,?_,legs_slice (legs_slice h false m) true m⟩
  · intro hz
    have hh := congrFun hz (duo i i)
    unfold φ at hh
    rw [slice_apply,slice_apply,he,he,ite_eq_left rfl,ite_eq_left rfl] at hh
    exact hi hh
  funext σ
  unfold φ
  rw [count_action,count_action,slice_apply,slice_apply]
  split_ifs with hx hy <;> simp [*]

theorem centered_half (G : Lattice X) (t u : ℝ) (hf : Half o ψ) :
    centered G o t u *ᵥ ψ = H G o t u *ᵥ ψ := by
  rw [centered,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,hf,sub_self,smul_zero,sub_zero]

theorem equal_half (hb : N o true *ᵥ ψ = N o false *ᵥ ψ)
    (h : legs G o t u *ᵥ ψ = (e:ℂ) • ψ) :
    At G o t u e ((shiba G o)ᴴ *ᵥ ψ) := by
  let φ := (shiba G o)ᴴ *ᵥ ψ
  have hu := shiba_gate G o
  have hr : shiba G o *ᵥ φ = ψ := Gate.undo hu _
  have hi : (N o true - N o false) *ᵥ (shiba G o *ᵥ φ) = (0:ℂ) • (shiba G o *ᵥ φ) := by
    rw [hr,Matrix.sub_mulVec,hb,sub_self,zero_smul]
  rw [Gate.eigen hu,act_sub,shiba_N_up,shiba_N_dn,Matrix.sub_mulVec,Matrix.sub_mulVec,
    Matrix.smul_mulVec,Matrix.one_mulVec,zero_smul,sub_eq_zero,eq_sub_iff_add_eq] at hi
  have hf : Half o φ := by rw [Half,Matrix.add_mulVec,hi]
  refine ⟨hf,?_⟩
  change H G o t u *ᵥ φ = (e:ℂ) • φ
  rw [← centered_half G t u hf,← act_legs,← Gate.eigen hu,hr,h]


/-- A canonical ground state also realizes the grand-canonical bottom
when the chemical potential is u/2. -/
theorem Ground.legs_psd (h : Ground G (spinOrder X) t u ψ) (hu : 0 < u) :
    (legs G (spinOrder X) t u - (energy G (spinOrder X) t u ψ:ℂ) • 1).PosSemidef := by
  obtain ⟨e,A,ha,hn,hp,he⟩ := bottom_legs G t hu
  obtain ⟨φ,hφ,hb,hk⟩ := legs_equal ha hn he
  have hat := equal_half hb hk
  have hh : (Electron.shiba G (spinOrder X))ᴴ *ᵥ φ ≠ 0 := by
    intro hz
    apply hφ
    rw [← Gate.undo (shiba_gate G (spinOrder X)) φ,hz,Matrix.mulVec_zero]
  obtain ⟨z,hz⟩ := normalize_wave _ (mass_pos hh)
  have hle := h.2.2 _ hz (hat.smul z).1
  rw [(hat.smul z).energy hz] at hle
  have hn' : (0:ℂ) ≤ (e:ℂ) - (energy G (spinOrder X) t u ψ:ℂ) := by
    rw [← Complex.ofReal_sub,Complex.nonneg_iff,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨sub_nonneg.mpr hle,rfl⟩
  have hx := hp.add (Matrix.PosSemidef.one.smul hn')
  rwa [sub_smul,sub_add_sub_cancel] at hx

theorem Ground.centered_psd (h : Ground G (spinOrder X) t u ψ) (hu : 0 < u) :
    (centered G (spinOrder X) t u - (energy G (spinOrder X) t u ψ:ℂ) • 1).PosSemidef := by
  rw [← act_legs,← (shiba_gate G (spinOrder X)).one,← act_smul,← act_sub]
  exact (h.legs_psd hu).conjTranspose_mul_mul_same _

theorem Ground.centered_eq (h : Ground G o t u ψ) :
    (centered G o t u - (energy G o t u ψ:ℂ) • 1) *ᵥ ψ = 0 := by
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,centered_half G t u h.2.1,
    h.eigen,sub_self]

theorem Ground.full_rayleigh (h : Ground G (spinOrder X) t u ψ) (hu : 0 < u) (φ : Ket X) :
    energy G (spinOrder X) t u ψ * mass φ ≤ (ev φ (centered G (spinOrder X) t u)).re := by
  have hh : 0 ≤ (ev φ (centered G (spinOrder X) t u -
      (energy G (spinOrder X) t u ψ:ℂ) • 1)).re :=
    (h.centered_psd hu).re_dotProduct_nonneg _
  rwa [ev_sub,ev_smul,ev_one,Complex.sub_re,← Complex.ofReal_mul,Complex.ofReal_re,
    sub_nonneg] at hh

end Hubbard.Electron
