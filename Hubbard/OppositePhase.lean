module

public import Hubbard.PhaseDisk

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



def rotor (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)

def orientedAngle (t : ℝ) (a : Bool) := if a then t else -t

theorem rotor_norm (t : ℝ) : ‖rotor t‖ = 1 := by simp [rotor,Complex.norm_exp]

theorem rotor_sum (s t : ℝ) : rotor (s+t) = rotor s * rotor t := by
  rw [rotor,rotor,rotor,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem rotor_arg {z : ℂ} (hz : ‖z‖ = 1) : rotor z.arg = z := by
  simpa [hz,rotor] using Complex.norm_mul_exp_arg_mul_I z

def midAngle (v : Bool → ℂ) := ((v true).arg + (v false).arg)/2

def halfAngle (v : Bool → ℂ) := ((v true).arg - (v false).arg)/2

theorem halfAngle_bound (v : Bool → ℂ) : |halfAngle v| ≤ Real.pi := by
  obtain ⟨ha,hb⟩ := abs_le.mp (Complex.abs_arg_le_pi (v true))
  obtain ⟨hc,hd⟩ := abs_le.mp (Complex.abs_arg_le_pi (v false))
  rw [halfAngle,abs_le]
  constructor <;> linarith

theorem pair_phase {v : Bool → ℂ} (h : ∀ a, ‖v a‖ = 1) (a : Bool) :
    rotor (midAngle v) * rotor (orientedAngle (halfAngle v) a) = v a := by
  rw [← rotor_sum,show midAngle v + orientedAngle (halfAngle v) a = (v a).arg by
    cases a <;> simp [midAngle,halfAngle,orientedAngle] <;> ring]
  exact rotor_arg (h a)



theorem bits_weight (S : Finset X) (a : X → ℂ) (u : X → Bool → ℂ) :
    bits S (fun i b => a i * u i b) = (∏ i ∈ S, a i) • bits S u := by
  rw [bits,bits,← Matrix.mul_smul,packed,packed,← Matrix.diagonal_smul]
  simp only [Finset.prod_mul_distrib, Pi.smul_def,smul_eq_mul]

def signedPhase (θ : X → ℝ) (i : X) (a : Bool) :=
  rotor (orientedAngle (θ i) a)

theorem bits_phase {v : X → Bool → ℂ} (hv : ∀ i a, ‖v i a‖ = 1) (S : Finset X) :
    ∃ (w : ℂ) (θ : X → ℝ), ‖w‖ = 1 ∧ (∀ i, |θ i| ≤ Real.pi) ∧
      bits S v = w • bits S (signedPhase θ) := by
  let γ (i) := rotor (midAngle (v i))
  let θ (i) := halfAngle (v i)
  refine ⟨∏ i ∈ S, γ i,θ,?_,fun i => halfAngle_bound _,?_⟩
  · simp [norm_prod,γ,rotor_norm]
  rw [← bits_weight]
  congr 1
  funext i a
  exact (pair_phase (hv i) a).symm



/-- Opposite phases on the two single-occupancy states, with the same
attenuation; the empty and double states are unchanged. -/
def damped (h θ : ℝ) (a b : Bool) : ℂ :=
  if a=b then 1 else (Real.exp (-h):ℂ) * rotor (orientedAngle θ a)

theorem damped_contract (hh : 0 ≤ h) (θ : ℝ) : Contract (damped h θ) := by
  let v (θ : ℝ) (a : Bool) := if a then rotor θ else 1
  have hv (θ a) : ‖v θ a‖ ≤ 1 := by cases a <;> simp [v,rotor_norm]
  have hh₁ := Contract.split _ _ (hv θ) (hv (-θ))
  have hx : Real.exp (-h) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)⟩
  have hy := hh₁.mix (agree_ok true) _ hx
  have he : rotor θ * rotor (-θ) = 1 := by rw [← rotor_sum];simp [rotor]
  convert hy using 1
  funext a b
  cases a <;> cases b <;> simp [damped,orientedAngle,v,agree,he,Complex.real_smul]

def phaseProduct (S : Finset X) (h : ℝ) (θ : X → ℝ) := packed S (fun i => damped h (θ i))

theorem phaseProduct_product (S : Finset X) (hh : 0 ≤ h) (θ : X → ℝ) : Product S (phaseProduct S h θ) :=
  packed_product fun _ _ => damped_contract hh _

theorem phaseProduct_clean (S : Finset X) (h : ℝ) (θ : X → ℝ) :
    Charge.clean S * phaseProduct S h θ = (Real.exp (-h))^S.card • bits S (signedPhase θ) := by
  have he (a : Bool) : a ≠ !a := by cases a <;> decide
  rw [phaseProduct,restrict_bits]
  simp only [damped,ite_eq_right (he _)]
  change bits S (fun i a => (Real.exp (-h):ℂ) * signedPhase θ i a) = _
  rw [bits_weight S (fun _ => (Real.exp (-h):ℂ)) (signedPhase θ),Finset.prod_const,
    ← Complex.ofReal_pow,Complex.coe_smul]


end Mask

end Charge
end Hubbard.Electron
