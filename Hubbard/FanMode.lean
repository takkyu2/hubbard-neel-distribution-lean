module

public import Hubbard.BondMode

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

open ChargeFlow
variable {L : ℕ} (he : Even (L+3))
local notation "Λ" => squareBox he
variable (ω : Ordering (Site L)) (i : Site L)
variable (d : Bond L)
local notation "j₀" => tip Λ d

def offPair := outgoing he ω d.1 - firstEdge he ω d

theorem offPair_eq : offPair he ω d =
    ∑ f ∈ (fan d.1).erase d, firstEdge he ω f := by
  exact (Finset.sum_erase_eq_sub (fan_start d)).symm

theorem off_comm : Commute (bad j₀) (offPair he ω d) := by
  rw [offPair_eq]
  refine Commute.sum_right _ _ _ fun f hf => ?_
  obtain ⟨hf,hm⟩ := Finset.mem_erase.mp hf
  rcases unmatched he (Ne.symm hf) with ha|ha
  · obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp hm
    cases b <;> simp [tip,squareBox] at ha
  exact make_away ω ha.1 ha.2

theorem outgoing_norm : ‖outgoing he ω i‖ ≤ 16 := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ 4
    (fun _ _ => make_norm ..)).trans ?_)
  rw [nsmul_eq_mul]
  linarith only [show ((fan i).card:ℝ) ≤ 4 by exact_mod_cast fan_bound i]

theorem off_norm : ‖offPair he ω d‖ ≤ 20 :=
  (norm_sub_le ..).trans ((add_le_add (outgoing_norm he ω d.1)
    (make_norm ω d.1 j₀)).trans_eq (by norm_num))

def amplitude (T r : ℝ) := (1 - Real.exp (-T)) * r

theorem edge_reset (T r : ℝ) :
    pairR ω (amplitude T r) d.1 j₀ =
    bad j₀ * firstResidual he ω d.1 T r +
      amplitude T r • (offPair he ω d * bad j₀) := by
  rw [pairR,both,(bad_comm d.1 j₀).eq,firstResidual,← mul_smul,mul_sub,Matrix.mul_smul,
    ← (off_comm he ω d).eq,offPair,mul_sub,firstEdge,born_pair_second,smul_sub,amplitude]
  abel
where
  born_pair_second : bad j₀ * make ω d.1 j₀ = make ω d.1 j₀ := by
    rw [make_swap ω d.1 j₀]
    exact born_pair ω ((squareBox he).ne d.1 d.2).symm

end Charge
end Hubbard.Electron
