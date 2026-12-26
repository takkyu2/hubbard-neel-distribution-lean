module

public import Hubbard.SpinSymmetry
public import XY.Fourier

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

variable (o : Ordering X)

def count (s : Bool) (σ : Config (Mode X)) : ℕ := ∑ i : X, if σ (i,s) then 1 else 0
def total (σ : Config (Mode X)) := count true σ + count false σ

theorem count_action (s : Bool) (ψ : Ket X) (σ : Config (Mode X)) :
    (N o s *ᵥ ψ) σ = (count s σ : ℂ) * ψ σ := by
  simp only [count,N,Matrix.sum_mulVec,Finset.sum_apply,n_eq,number_action,Nat.cast_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by cases σ (i,s) <;> simp

theorem N_diag (s : Bool) :
    N o s = Matrix.diagonal (fun σ => (count s σ : ℂ)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [count_action,Matrix.mulVec_diagonal]

theorem total_diag : N o true + N o false = Matrix.diagonal (fun σ => (total σ : ℂ)) := by
  rw [N_diag,N_diag]
  simp only [total,Nat.cast_add,Matrix.diagonal_add]

theorem count_iff (s : Bool) (ψ : Ket X) (b : ℕ) :
    N o s *ᵥ ψ = (b:ℂ) • ψ ↔ ∀ σ, ψ σ ≠ 0 → count s σ = b := by
  constructor
  · intro h σ hσ
    have he := congrFun h σ
    rw [count_action,Pi.smul_apply,smul_eq_mul] at he
    exact_mod_cast mul_right_cancel₀ hσ he
  intro h
  funext σ
  rw [count_action,Pi.smul_apply,smul_eq_mul]
  by_cases he : ψ σ = 0
  · simp [he]
  rw [h σ he]

theorem half_iff (ψ : Ket X) :
    Half o ψ ↔ ∀ σ, ψ σ ≠ 0 → total σ = Fintype.card X := by
  rw [Half,total_diag]
  constructor
  · intro h σ hσ
    have he := congrFun h σ
    rw [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul,size] at he
    exact_mod_cast mul_right_cancel₀ hσ he
  intro h
  funext σ
  rw [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul,size]
  by_cases he : ψ σ = 0
  · simp [he]
  rw [h σ he]

theorem half_nonempty : ∃ ψ : Ket X, mass ψ = 1 ∧ Half o ψ := by
  let σ : Config (Mode X) := fun i => i.2
  let ψ : Ket X := fun τ => if τ = σ then 1 else 0
  refine ⟨ψ,?_,(half_iff _ _).mpr ?_⟩
  · simp [ψ,mass,apply_ite (fun z : ℂ => ‖z‖),ite_pow]
  intro τ h
  have he : τ = σ := by simpa [ψ] using h
  subst τ
  simp [σ,total,count]

theorem ground_exists (G : Lattice X) (t U : ℝ) : ∃ ψ, Ground G o t U ψ := by
  let K := {ψ : Ket X | mass ψ = 1 ∧ Half o ψ}
  have hc : IsCompact K := by
    refine (unit_compact _).inter_right (isClosed_eq (f := fun ψ : Ket X =>
      (N o true + N o false) *ᵥ ψ) (g := fun ψ => size X • ψ) ?_ ?_)
    · apply continuous_pi
      intro i
      simp only [Matrix.mulVec,dotProduct]
      fun_prop
    fun_prop
  have he : Continuous (energy G o t U) := Complex.continuous_re.comp (continuous_ev _)
  obtain ⟨ψ,hψ,hm⟩ := hc.exists_isMinOn (half_nonempty o) he.continuousOn
  exact ⟨ψ,hψ.1,hψ.2,fun η hn hh => hm ⟨hn,hh⟩⟩

section Slice
variable {M : Type} [Fintype M] (f : Config M → ℕ) (k : ℕ)

def slice : Op M := Matrix.diagonal fun σ => if f σ = k then 1 else 0

theorem slice_apply (ψ : Wave M) (σ : Config M) :
    (slice f k *ᵥ ψ) σ = if f σ = k then ψ σ else 0 := by
  simp [slice,Matrix.mulVec_diagonal]

theorem slice_adj : (slice f k)ᴴ = slice f k := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i
  split <;> simp [IsSelfAdjoint]

theorem slice_comm {A : Op M} (h : Commute A (Matrix.diagonal (fun σ => (f σ:ℂ)))) :
    Commute A (slice f k) := by
  show A * slice f k = slice f k * A
  ext i j : 1
  have he := Matrix.ext_iff.mpr h.eq i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm _ (A i j)] at he
  rw [slice,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hz : A i j = 0
  · simp [hz]
  have hf : f j = f i := by exact_mod_cast mul_left_cancel₀ hz he
  rw [hf,mul_comm]

theorem comm_eigen {A B : Op M} {ψ : Wave M} {e : ℂ} (h : Commute A B)
    (he : B *ᵥ ψ = e • ψ) : B *ᵥ (A *ᵥ ψ) = e • A *ᵥ ψ := by
  rw [Matrix.mulVec_mulVec,← h.eq,← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul]

theorem smul_eigen {A : Op M} {ψ : Wave M} {e : ℂ} (c : ℂ)
    (he : A *ᵥ ψ = e • ψ) : A *ᵥ (c • ψ) = e • (c • ψ) := by
  rw [Matrix.mulVec_smul,he,smul_comm]

theorem mass_zero {ψ : Wave M} (h : mass ψ = 0) : ψ = 0 := by
  funext σ
  exact by_contra fun he => (mass_pos_at (σ := σ) (v := ψ) he).ne' h

theorem mass_pos {ψ : Wave M} (h : ψ ≠ 0) : 0 < mass ψ :=
  (mass_nonneg ψ).lt_of_ne (fun he => h (mass_zero he.symm))

theorem mass_zero_wave : mass (0 : Wave M) = 0 := by simp [mass]

end Slice
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion
open scoped ComplexOrder

variable {X : Type} [Fintype X]

variable {G : Lattice X} {o : Ordering X} {ψ : Ket X} {t U : ℝ}

theorem Ground.rayleigh (h : Ground G o t U ψ) (φ : Ket X) (hf : Half o φ) :
    energy G o t U ψ * mass φ ≤ energy G o t U φ := by
  by_cases h0 : φ = 0
  · subst φ; simp [mass_zero_wave,energy,ev]
  obtain ⟨z,hz⟩ := normalize_wave φ (mass_pos h0)
  have he := h.2.2 _ hz (smul_eigen z hf)
  have hp := mul_le_mul_of_nonneg_right he (mass_nonneg φ)
  rw [mass_smul] at hz
  unfold energy at *
  rw [ev_scale,Complex.smul_re,smul_eq_mul,mul_right_comm _ _ (mass φ),hz,one_mul] at hp
  exact hp

def canonical : Operator X := slice total (Fintype.card X)

theorem projected (o : Ordering X) (φ : Ket X) : Half o (canonical *ᵥ φ) := by
  rw [half_iff]
  intro σ h
  by_contra he
  exact h (by rw [canonical,slice_apply,ite_eq_right he])

theorem Half.invariant (h : Half o ψ) : canonical *ᵥ ψ = ψ := by
  funext σ
  rw [canonical,slice_apply]
  by_cases he : ψ σ = 0
  · simp [he]
  rw [ite_eq_left ((half_iff o ψ).mp h σ he)]

theorem eigen_hermitian {M : Type} [Fintype M] {A : Op M} (ha : A.IsHermitian) (e : ℝ)
    (P : Op M) (hp : ∀ ψ, e * mass (P *ᵥ ψ) ≤ (ev (P *ᵥ ψ) A).re) :
    (Pᴴ * (A - (e:ℂ) • 1) * P).PosSemidef := by
  apply ev_real_le_posSemidef
  · unfold Matrix.IsHermitian
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,ha.eq,
      Complex.star_def,Complex.conj_ofReal,mul_assoc]
  intro φ
  rw [← ev_post,ev_sub,ev_smul,ev_one,Complex.sub_re,← Complex.ofReal_mul,Complex.ofReal_re]
  exact sub_nonneg.mpr (hp φ)

theorem Ground.eigen (h : Ground G o t U ψ) :
    H G o t U *ᵥ ψ = (energy G o t U ψ : ℂ) • ψ := by
  let E := energy G o t U ψ
  have hp := eigen_hermitian (A := H G o t U) (H_adj G o t U) E canonical
    (fun φ => h.rayleigh _ (projected o φ))
  have he := (quadratic_kernel (φ := ψ) hp).mp (by
    rw [← ev_post,h.2.1.invariant,ev_sub,ev_smul,ev_one,h.1,Complex.ofReal_one,mul_one,
      Complex.sub_re,Complex.ofReal_re]
    exact sub_self _)
  have hj : Half o (H G o t U *ᵥ ψ) := comm_eigen (H_total G o t U) h.2.1
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h.2.1.invariant,Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, show (canonical : Operator X)ᴴ = canonical from slice_adj _ _,
    Matrix.mulVec_sub,Matrix.mulVec_smul,hj.invariant,h.2.1.invariant,sub_eq_zero] at he
  exact he

/-- The half-filled eigenspace at energy e. Vectors are not required to be normalized. -/
def At (G : Lattice X) (o : Ordering X) (t U e : ℝ) (ψ : Ket X) : Prop :=
  Half o ψ ∧ H G o t U *ᵥ ψ = (e:ℂ) • ψ

theorem Ground.at_energy (h : Ground G o t U ψ) : At G o t U (energy G o t U ψ) ψ :=
  ⟨h.2.1,h.eigen⟩

variable {e : ℝ}

theorem At.smul (h : At G o t U e ψ) (z : ℂ) : At G o t U e (z • ψ) :=
  ⟨smul_eigen z h.1,smul_eigen z h.2⟩

theorem At.plus (h : At G o t U e ψ) : At G o t U e (TotalPlus o *ᵥ ψ) :=
  ⟨comm_eigen (plus_total o) h.1,comm_eigen (plus_H _ _ _ _) h.2⟩

theorem At.minus (h : At G o t U e ψ) : At G o t U e (TotalMinus o *ᵥ ψ) :=
  ⟨comm_eigen (minus_total o) h.1,comm_eigen (minus_H _ _ _ _) h.2⟩

theorem At.energy (h : At G o t U e ψ) (hn : mass ψ = 1) : energy G o t U ψ = e :=
  congrArg Complex.re (Gate.ev_eigen h.2 hn)

theorem At.slice (h : At G o t U e ψ) (m : ℕ) :
    At G o t U e (Electron.slice (count true) m *ᵥ ψ) := by
  constructor
  · apply comm_eigen _ h.1
    apply Commute.add_right <;> symm <;> apply slice_comm <;> rw [← N_diag] <;> exact N_comm ..
  apply comm_eigen _ h.2
  symm
  apply slice_comm
  rw [← N_diag]
  exact (N_H ..).symm

theorem At.support (h : At G o t U e ψ) {σ} (hv : ψ σ ≠ 0) :
    ∃ φ, At G o t U e φ ∧ φ ≠ 0 ∧ N o true *ᵥ φ = (count true σ:ℂ) • φ := by
  let φ := Electron.slice (count true) (count true σ) *ᵥ ψ
  refine ⟨φ,h.slice _,?_,(count_iff ..).mpr ?_⟩
  · intro he
    exact hv (by simpa only [φ,slice_apply,ite_true,Pi.zero_apply] using congrFun he σ)
  intro τ hτ
  by_contra hn
  exact hτ (by simp [φ,slice_apply,hn])

end Hubbard.Electron
