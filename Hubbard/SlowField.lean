module

public import Hubbard.MarkRate
public import Hubbard.FlashSeat
public import Hubbard.HeatMode

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
open Mask
variable {o} {G : Lattice X} {d m n : ℕ}

variable {b b' c : ℝ}


namespace Mask

variable {f g : X → Table}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Operator X →L[ℝ] E}
variable {h θ s t η : ℝ} {z : ℂ}

variable {v : X → ℝ}



def localField (o : Ordering X) (S : Finset X) (w : X → Bool → ℂ) :=
  ∑ i ∈ S, (w i true • single o i true + w i false • single o i false)

def Admissible (o : Ordering X) (S : Finset X) (D : Operator X) :=
  ∃ w : X → Bool → ℂ, (∀ i ∈ S, ∀ a, ‖1-2*w i a‖ ≤ 1) ∧ D = localField o S w

theorem duo_field (hd : Duo o x y A) (hx : x ∈ S) (hy : y ∈ S) : Admissible o S A := by
  let u (x i : X) : ℂ := if i=x then 1 else 0
  have hh (x i) : ‖1-2*u x i‖ ≤ 1 := by dsimp [u];split <;> norm_num
  have hi {x : X} (hx : x ∈ S) (a : Bool) : (∑ i ∈ S, u x i • single o i a) = single o x a := by
    simp [u,ite_smul,hx]
  cases hd with
  | first =>
    refine ⟨fun i a => if a then u x i else 0,?_,?_⟩
    · intro i _ a;cases a <;> simp [hh]
    simp [localField,hi hx]
  | second =>
    refine ⟨fun i a => if a then 0 else u y i,?_,?_⟩
    · intro i _ a;cases a <;> simp [hh]
    simp [localField,hi hy]
  | both =>
    refine ⟨fun i a => if a then u x i else u y i,?_,?_⟩
    · intro i _ a;cases a <;> simp [hh]
    simp [localField,Finset.sum_add_distrib,hi hx,hi hy]

def occupancy (w : Bool → ℂ) (a b : Bool) := if a=b then 0 else w a

theorem local_projection (o : Ordering X) (i : X) (w : Bool → ℂ) :
    w true • single o i true + w false • single o i false = atSite i (occupancy w) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  simp only [Record.single,Matrix.add_mulVec,Matrix.smul_mulVec,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,← Matrix.mulVec_mulVec,action,Matrix.sub_mulVec,Pi.sub_apply,
    Matrix.one_mulVec,n_eq,number_action]
  cases h : σ (i,true) <;> cases g : σ (i,false) <;> simp [h,g,occupancy]



open NormedSpace

theorem localField_diag (o : Ordering X) (S : Finset X) (w : X → Bool → ℂ) :
    localField o S w = Matrix.diagonal (fun σ => ∑ i ∈ S,
      occupancy (w i) (σ (i,true)) (σ (i,false))) := by
  simp only [localField,local_projection,atSite]
  ext σ ρ : 1
  by_cases h : σ = ρ <;> simp [Matrix.sum_apply,h]

theorem localField_heat (o : Ordering X) (S : Finset X) (w : X → Bool → ℂ) (s : ℝ) :
    heat (localField o S w) s = packed S (fun i a b =>
      Complex.exp (-(s:ℂ) * occupancy (w i) a b)) := by
  rw [localField_diag,heat,Flow.U,Matrix.diagonal_neg,← Matrix.diagonal_smul,
    Matrix.exp_diagonal,packed]
  congr 1
  funext σ
  rw [← Complex.exp_sum,← Finset.mul_sum,Complex.exp_eq_exp_ℂ]
  have h (g : Config (Mode X) → ℂ) : exp g σ = exp (g σ) :=
    map_exp (Pi.evalRingHom _ σ) (continuous_apply σ) _
  rw [h,Pi.smul_apply,Complex.real_smul,neg_mul,mul_neg]



def slowField (o : Ordering X) (S : Finset X) (v : X → ℝ) :=
  localField o S (fun i => fieldRate (attenuation S) (v i) (duration S))

theorem slow_allowed (o : Ordering X) (S : Finset X) (hv : ∀ i, |v i| ≤ Real.pi) :
    Admissible o S (slowField o S v) :=
  ⟨_,fun i _ a => mark_allowed S (hv i) a,rfl⟩

theorem slow_heat (o : Ordering X) (S : Finset X) (v : X → ℝ) (s : ℝ) :
    heat (slowField o S v) s =
      phaseProduct S (s/duration S * attenuation S) (fun i => s/duration S * v i) := by
  rw [slowField,localField_heat,phaseProduct]
  congr 1
  funext i a b
  by_cases h : a=b
  · simp [occupancy,h,damped]
  rw [occupancy,damped,ite_eq_right h,ite_eq_right h,phase_rate]

theorem slow_terminal (o : Ordering X) (S : Finset X) (v : X → ℝ) :
    Charge.clean S * heat (slowField o S v) (duration S) =
      (Real.exp (-attenuation S))^S.card • bits S (signedPhase v) := by
  rw [slow_heat,div_self (duration_pos S).ne',one_mul]
  simp only [one_mul,phaseProduct_clean]



theorem Product.slow (o : Ordering X) (h : Product S A)
    (hs : ∀ (z : ℂ), ‖z‖ ≤ 1 → ∀ v : X → ℝ, (∀ i, |v i| ≤ Real.pi) →
      ‖W (Charge.clean S * (z • heat (slowField o S v) (duration S)))‖ ≤ c) :
    ‖W (Charge.clean S * A)‖ ≤ Real.exp 1 * c := by
  refine h.disk ?_
  intro z hz v hv
  obtain ⟨w,θ,hw,hθ,he⟩ := bits_phase hv S
  have h' := hs (z*w) (by rwa [norm_mul,hw,mul_one]) θ hθ
  rw [Matrix.mul_smul,slow_terminal,smul_comm (z*w) ((Real.exp (-attenuation S))^S.card),
    map_smul W ((Real.exp (-attenuation S))^S.card),norm_smul,
    Real.norm_of_nonneg (by positivity)] at h'
  rw [he,smul_smul]
  exact (le_mul_of_one_le_left (norm_nonneg _) (attenuation_loss S)).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le)


end Mask

end Charge
end Hubbard.Electron
