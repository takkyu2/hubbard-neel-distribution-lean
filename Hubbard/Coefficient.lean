module

public import Hubbard.Balance
public import Hubbard.Reflection

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

/-- All spin-up modes before all spin-down modes. -/
def spinOrder (X : Type) [Fintype X] : Ordering X where
  toFun p := if p.2 then order X p.1 else Fintype.card X + order X p.1
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    have hi : order X i < Fintype.card X := (Fintype.equivFin X i).isLt
    have hj : order X j < Fintype.card X := (Fintype.equivFin X j).isLt
    cases a <;> cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at e ⊢
    all_goals first | exact ⟨(order X).injective (by omega),trivial⟩ | omega

def duo (σ τ : Config X) : Config (Mode X) := fun p => if p.2 then σ p.1 else τ p.1

def duoEquiv (X : Type) : (Config X × Config X) ≃ Config (Mode X) where
  toFun p := duo p.1 p.2
  invFun v := (fun i => v (i,true),fun i => v (i,false))
  left_inv _ := rfl
  right_inv v := by funext ⟨i,b⟩; cases b <;> rfl

def coeff (ψ : Ket X) : Op X := Matrix.of fun σ τ => ψ (duo σ τ)
def ket (W : Op X) : Ket X := fun v => W (fun i => v (i,true)) (fun i => v (i,false))

omit [Fintype X] in section

theorem coeff_apply (ψ : Ket X) (σ τ : Config X) : coeff ψ σ τ = ψ (duo σ τ) := rfl
theorem coeff_ket (W : Op X) : coeff (ket W) = W := rfl
theorem ket_coeff (ψ : Ket X) : ket (coeff ψ) = ψ := by
  funext v
  exact congrArg ψ ((duoEquiv X).right_inv v)
theorem coeff_injective : Function.Injective (coeff (X:=X)) :=
  Function.LeftInverse.injective (g:=ket) ket_coeff

theorem coeff_add (ψ φ : Ket X) : coeff (ψ+φ) = coeff ψ + coeff φ := rfl
theorem coeff_sub (ψ φ : Ket X) : coeff (ψ-φ) = coeff ψ - coeff φ := rfl
theorem coeff_smul (z : ℂ) (ψ : Ket X) : coeff (z • ψ) = z • coeff ψ := rfl
theorem coeff_zero : coeff (0 : Ket X) = 0 := rfl
theorem coeff_sum {ι : Type} (s : Finset ι) (f : ι → Ket X) :
    coeff (∑ i ∈ s, f i) = ∑ i ∈ s, coeff (f i) := by
  ext σ τ : 1
  simp only [Matrix.sum_apply,coeff_apply,Finset.sum_apply]

end

theorem coeff_inner (ψ φ : Ket X) :
    ((coeff ψ)ᴴ * coeff φ).trace = ∑ v, conj (ψ v) * φ v := by
  rw [← (duoEquiv X).sum_comp (fun v => conj (ψ v) * φ v),Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,coeff_apply]
  rfl

def number (σ : Config X) : ℕ := ∑ i : X, if σ i then 1 else 0
def allowed (σ : Config X) : Prop := number σ = Fintype.card X / 2

theorem half_size (he : Even (Fintype.card X)) :
    size X / 2 = (↑(Fintype.card X / 2) : ℂ) := by
  rw [div_eq_iff (by norm_num : (2 : ℂ) ≠ 0),size]
  exact_mod_cast (Nat.div_mul_cancel (even_iff_two_dvd.mp he)).symm

open Reflection
theorem balanced_coeff (he : Even (Fintype.card X)) (o : Ordering X) (ψ : Ket X) :
    Balanced o ψ ↔ Within allowed (coeff ψ) := by
  simp only [Balanced,half_size he,count_iff]
  constructor
  · intro h σ τ hn
    exact ⟨h true (duo σ τ) hn,h false (duo σ τ) hn⟩
  intro h s v hv
  obtain ⟨⟨σ,τ⟩,rfl⟩ := (duoEquiv X).surjective v
  cases s
  · exact (h σ τ hv).2
  exact (h σ τ hv).1

def parity (σ : Config X) := wavePhase (fun _ => (-1:ℂ)) σ
theorem parity_sq (σ : Config X) : parity σ * parity σ = 1 :=
  (show Signs (fun _ : X => (-1:ℂ)) from fun _ => by norm_num).wave σ

theorem spinOrder_apply (i : X) (s : Bool) : spinOrder X (i,s) =
    if s then order X i else Fintype.card X + order X i := rfl

theorem phase_up (i : X) (σ τ : Config X) :
    wavePhase (before (spinOrder X) (i,true)) (duo σ τ) =
      wavePhase (before (order X) i) σ := by
  simp only [wavePhase,Fintype.prod_prod_type,Fintype.prod_bool]
  apply Finset.prod_congr rfl
  intro j _
  have hi : order X i < Fintype.card X := (Fintype.equivFin X i).isLt
  have hn : ¬ Fintype.card X + order X j < order X i := by omega
  simp only [before,duo,spinOrder_apply,Bool.false_eq_true,ite_false,ite_true,hn]
  simp

theorem phase_dn (i : X) (σ τ : Config X) :
    wavePhase (before (spinOrder X) (i,false)) (duo σ τ) =
      parity σ * wavePhase (before (order X) i) τ := by
  simp only [parity,wavePhase,Fintype.prod_prod_type,Fintype.prod_bool,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hj : order X j < Fintype.card X := (Fintype.equivFin X j).isLt
  have hn : order X j < Fintype.card X + order X i := by omega
  simp only [before,duo,spinOrder_apply,Bool.false_eq_true,ite_false,ite_true,hn,Nat.add_lt_add_iff_left]

omit [Fintype X] in
theorem duo_up (i : X) (b : Bool) (σ τ : Config X) :
    @Function.update (Mode X) (fun _ => Bool) (fun a b => Classical.propDecidable (a=b)) (duo σ τ) (i,true) b = duo (Function.update σ i b) τ := by
  funext ⟨j,a⟩
  cases a <;> simp [duo,Function.update_apply]

omit [Fintype X] in
theorem duo_dn (i : X) (b : Bool) (σ τ : Config X) :
    @Function.update (Mode X) (fun _ => Bool) (fun a b => Classical.propDecidable (a=b)) (duo σ τ) (i,false) b = duo σ (Function.update τ i b) := by
  funext ⟨j,a⟩
  cases a <;> simp [duo,Function.update_apply]

theorem coeff_up (i : X) (b : Bool) (ψ : Ket X) :
    coeff (c (spinOrder X) (i,true) b *ᵥ ψ) = c (order X) i b * coeff ψ := by
  ext σ τ : 1
  change (c _ _ _ *ᵥ ψ) (duo σ τ) = (c (order X) i b *ᵥ fun ξ => ψ (duo ξ τ)) σ
  rw [c_action,c_action,phase_up]
  rw [duo_up]
  rfl

theorem coeff_dn (i : X) (b : Bool) (ψ : Ket X) :
    coeff (c (spinOrder X) (i,false) b *ᵥ ψ) =
      Matrix.diagonal parity * (coeff ψ * (c (order X) i b)ᵀ) := by
  ext σ τ : 1
  rw [Matrix.diagonal_mul]
  change (c _ _ _ *ᵥ ψ) (duo σ τ) =
    parity σ * ((fun ξ => ψ (duo σ ξ)) ᵥ* (c (order X) i b)ᵀ) τ
  rw [Matrix.vecMul_transpose,c_action,c_action,phase_dn]
  rw [duo_dn]
  change (if τ i = b then _ else _) = _
  split <;> simp [mul_assoc]

def E (i j : X) : Op X := c (order X) i true * c (order X) j false
def density (i : X) : Op X := E i i
def bond (i j : X) : Op X := E i j + E j i
def kinetic (G : Lattice X) (t : ℝ) : Op X :=
  (-(t:ℂ)) • ∑ i, ∑ a, bond i (G.next i a)

theorem coeff_bilinear_up (i j : X) (ψ : Ket X) :
    coeff (bilinear (spinOrder X) i true j true *ᵥ ψ) = E i j * coeff ψ := by
  rw [bilinear,create,destroy,← Matrix.mulVec_mulVec,coeff_up,coeff_up,E,mul_assoc]

theorem coeff_bilinear_dn (i j : X) (ψ : Ket X) :
    coeff (bilinear (spinOrder X) i false j false *ᵥ ψ) = coeff ψ * (E i j)ᵀ := by
  rw [bilinear,create,destroy,← Matrix.mulVec_mulVec,coeff_dn,coeff_dn,E,Matrix.transpose_mul,
    mul_assoc (Matrix.diagonal _) _ _,← mul_assoc (Matrix.diagonal _) (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal]
  simp only [parity_sq,Matrix.diagonal_one,one_mul,mul_assoc]

theorem c_transpose (i : X) (b : Bool) :
    (c (order X) i b)ᵀ = c (order X) i (!b) := by
  rw [← c_adj]
  ext σ τ : 1
  rw [Matrix.transpose_apply,Matrix.conjTranspose_apply,Complex.star_def]
  have hx : (c (order X) i b *ᵥ Pi.single σ 1) τ = c (order X) i b τ σ := by
    rw [Matrix.mulVec_single]
    simp
  rw [← hx,c_action]
  simp [Pi.single_apply,apply_ite conj,((before_sign (order X) i).wave.real)]

theorem E_transpose (i j : X) : (E i j)ᵀ = E j i := by
  simp [E,Matrix.transpose_mul,c_transpose]
theorem E_adj (i j : X) : (E i j)ᴴ = E j i := by
  simp [E,Matrix.conjTranspose_mul,c_adj]
theorem bond_transpose (i j : X) : (bond i j)ᵀ = bond i j := by
  simp [bond,E_transpose,add_comm]
theorem kinetic_adj (G : Lattice X) (t : ℝ) : (kinetic G t).IsHermitian := by
  simp only [Matrix.IsHermitian,kinetic,bond,Matrix.conjTranspose_smul,star_neg,Complex.star_def,
    Complex.conj_ofReal,Matrix.conjTranspose_sum,Matrix.conjTranspose_add,E_adj,add_comm]

theorem coeff_link (i j : X) (ψ : Ket X) :
    coeff ((∑ s, link (spinOrder X) i j s) *ᵥ ψ) =
      bond i j * coeff ψ + coeff ψ * bond i j := by
  simp only [Fintype.sum_bool,link,Matrix.add_mulVec,coeff_add,coeff_bilinear_up,
    coeff_bilinear_dn,E_transpose,bond,add_mul,mul_add]
  abel

theorem coeff_hopping (G : Lattice X) (ψ : Ket X) :
    coeff (hopping G (spinOrder X) *ᵥ ψ) =
    (∑ i, ∑ a, bond i (G.next i a)) * coeff ψ + coeff ψ * (∑ i, ∑ a, bond i (G.next i a)) := by
  have hl (i j : X) := coeff_link i j ψ
  simp only [Matrix.sum_mulVec,coeff_sum] at hl
  simp only [hopping,Matrix.sum_mulVec,coeff_sum,hl,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]

theorem coeff_doublons (ψ : Ket X) :
    coeff (doublons (spinOrder X) *ᵥ ψ) = ∑ i, density i * coeff ψ * density i := by
  simp only [doublons,n,density,Matrix.sum_mulVec,coeff_sum,← Matrix.mulVec_mulVec,
    coeff_bilinear_up,coeff_bilinear_dn,E_transpose,mul_assoc]

theorem coeff_residual (G : Lattice X) (t u e : ℝ) (ψ : Ket X) :
    coeff (H G (spinOrder X) t (-u) *ᵥ ψ - (e:ℂ) • ψ) =
      Reflection.residual (kinetic G t) density u e (coeff ψ) := by
  simp only [H,Matrix.add_mulVec,Matrix.smul_mulVec,coeff_sub,coeff_add,coeff_smul,coeff_hopping,
    coeff_doublons,Reflection.residual,kinetic,Complex.ofReal_neg,Matrix.smul_mul,Matrix.mul_smul,
    smul_add]
  simp only [neg_smul,sub_eq_add_neg]

open Reflection

variable {G : Lattice X} {o : Ordering X} {t u e : ℝ} {ψ φ : Ket X}

/-- Equality in the canonical bound, also for unnormalised states. -/
theorem Ground.equality (h : Ground G o t u ψ) (hf : Half o φ)
    (he : energy G o t u φ = energy G o t u ψ * mass φ) :
    H G o t u *ᵥ φ = (energy G o t u ψ:ℂ) • φ := by
  have hp := eigen_hermitian (A:=H G o t u) (H_adj G o t u) (energy G o t u ψ) canonical
    (fun ξ => h.rayleigh _ (projected o ξ))
  have hz := (quadratic_kernel (φ:=φ) hp).mp (by
    rw [← ev_post,hf.invariant,ev_sub,ev_smul,ev_one,Complex.sub_re,← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact sub_eq_zero.mpr he)
  have hj : Half o (H G o t u *ᵥ φ) := comm_eigen (H_total G o t u) hf
  rwa [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hf.invariant,Matrix.sub_mulVec,
    Matrix.smul_mulVec,Matrix.one_mulVec,show (canonical : Operator X)ᴴ = canonical from slice_adj _ _,
    Matrix.mulVec_sub,Matrix.mulVec_smul,hj.invariant,hf.invariant,sub_eq_zero] at hz

theorem rayleigh_trace (G : Lattice X) (t u e : ℝ) (A : Op X) :
    (Aᴴ * residual (kinetic G t) density u e A).trace.re =
    energy G (spinOrder X) t (-u) (ket A) - e * mass (ket A) := by
  have h := coeff_inner (ket A) ((H G (spinOrder X) t (-u) - (e:ℂ) • 1) *ᵥ ket A)
  change _ = ev (ket A) _ at h
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,coeff_residual,coeff_ket,
    ev_sub,ev_smul,ev_one] at h
  rw [h,Complex.sub_re,← Complex.ofReal_mul,Complex.ofReal_re]
  rfl

theorem Ground.reflection (h : Ground G (spinOrder X) t (-u) ψ)
    (he : Even (Fintype.card X)) (hu : 0 < u) :
    Minimum allowed (kinetic G t) density u (energy G (spinOrder X) t (-u) ψ) := by
  have hb (A : Op X) (hA : Within allowed A) : Half (spinOrder X) (ket A) :=
    ((balanced_iff (spinOrder X) (ket A)).mp ((balanced_coeff he _ (ket A)).mpr hA)).1
  refine ⟨kinetic_adj G t,fun i => E_adj i i,hu,?_,?_⟩
  · intro A hA
    rw [rayleigh_trace]
    exact sub_nonneg.mpr (h.rayleigh _ (hb A hA))
  intro A hA h0
  rw [rayleigh_trace,sub_eq_zero] at h0
  have hh := h.equality (hb A hA) h0
  simpa only [coeff_residual,coeff_ket,coeff_zero] using congrArg coeff (sub_eq_zero.mpr hh)

theorem At.coefficient (h : At G (spinOrder X) t (-u) e ψ) :
    residual (kinetic G t) density u e (coeff ψ) = 0 := by
  rw [← coeff_residual,h.2,sub_self,coeff_zero]

end Hubbard.Electron
