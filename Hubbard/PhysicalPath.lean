module

public import Hubbard.MarkedInterval
public import Hubbard.SlowField

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record
namespace Branch
variable {I : Type} [Fintype I] {M : Submonoid (I → ℂ)} {a b : ℝ}
    {F G : I → Operator X}

open Charge Support
variable {Λ : Lattice X}

/-- Contraction tested on the original electron Hilbert space. -/
def Physical (Λ : Lattice X) (M : Submonoid (I → ℂ)) (F : I → Operator X) :=
  Safe M (fun i => act (shiba Λ (spinOrder X))ᴴ (F i)) 1

omit [Fintype I] in
theorem Physical.one : Physical Λ M (1 : I → Operator X) := by
  unfold Physical
  simp only [Pi.one_apply,(shiba_gate ..).adj.one]
  exact Simple.one.safe

theorem Physical.mul (h : Physical Λ M F) (g : Physical Λ M G) : Physical Λ M (F*G) := by
  unfold Physical at *
  simp only [Pi.mul_apply,(shiba_gate ..).adj.act_mul]
  simpa only [one_mul, Pi.mul_def] using h.mul g

theorem Physical.contract {z : I → ℂ} (h : Physical Λ M F) (hz : Budget M z) :
    ‖∑ i, z i • F i‖ ≤ 1 := by
  rw [← gate_eq (shiba_gate Λ (spinOrder X)).adj,act_sum]
  simp only [act_smul]
  exact Safe.contraction h hz

theorem gate_flow {U : Operator X} (hu : IsGate U) (A : Operator X) (s : ℝ) :
    act U (Flow.U A s) = Flow.U (act U A) s := by
  let +nondep : NormedAlgebra ℚ (Op (Mode X)) := .restrictScalars ℚ ℝ _
  let y : (Operator X)ˣ := ⟨Uᴴ,U,hu,hu.rev⟩
  have he : act U (s • A) = s • act U A := by rw [← Complex.coe_smul,act_smul,Complex.coe_smul]
  rw [Flow.U,Flow.U,← he]
  exact (exp_units_conj y _).symm

def penalty (o : Ordering X) (w : X × Bool → ℂ) :=
  ∑ p : X × Bool, ((1-w p)/2) • Record.single o p.1 p.2

def Permitted (o : Ordering X) (M : Submonoid (I → ℂ)) (Y : Finset X) (D : I → Operator X) :=
  ∃ w : X × Bool → I → ℂ, (∀ p, w p ∈ M) ∧ (∀ p, p.1 ∉ Y → w p = 1) ∧
    ∀ i, D i = penalty o (fun p => w p i)

theorem actual_tilt (Λ : Lattice X) (r e : ℝ) (w : X × Bool → ℂ) :
    act (shiba Λ (spinOrder X)) (Signal.tilt Λ r 1 e w) =
    -(Current.shifted Λ (spinOrder X) r 1 e + penalty (spinOrder X) w) := by
  have hn (U V : Operator X) : act U (-V) = -act U V := by
    simp only [act,mul_neg,neg_mul]
  simp only [Signal.tilt,Signal.addField,act_add,act_smul,act_sum,pin_single,hn,
    Complex.ofReal_one,Current.shift_ring,penalty,neg_add,Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  module

variable {r e s : ℝ} {Y : Finset X}

omit [Fintype I] in
theorem Physical.heat (hg : (generator Λ r 1 e).PosSemidef) (hs : 0 ≤ s)
    (hf : Permitted (spinOrder X) M Y F) :
    Physical Λ M (fun i => Charge.heat (Current.shifted Λ (spinOrder X) r 1 e + F i) s) := by
  obtain ⟨w,hw,_,hf⟩ := hf
  unfold Physical
  simp only [hf,Charge.heat,← actual_tilt,← gate_flow (shiba_gate ..),Current.move_back (shiba_gate ..)]
  exact marked_interval Λ r 1 e zero_le_one hs hg hw

end Branch
end Record
end Hubbard.Electron
