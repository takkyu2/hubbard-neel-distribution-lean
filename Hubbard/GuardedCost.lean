module

public import Hubbard.WallSplit

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Charge Electron.Exchange Transverse
namespace LocalTurn
variable {L : ℕ} (he : Even (L+3))
local notation "Γ" => squareBox he
local notation "Y" => Site L
local notation "ω" => spinOrder Y
variable {ψ : Ket (Site L)} {p r : ℝ} {C S : Finset (Bond L)}

variable {v a : Site L → ℝ} {m d : ℝ}

variable {I : Finset (Site L)}

variable {he}

theorem Guarded.control_back (h : Guarded he S I r m d v a)
    (hn : mass ψ = 1)
    (hw : Wins (box he S r v a) (forward he (contact he S I) r *ᵥ ψ)) :
    Controlled he S I r m d ψ := by
  refine ⟨hn,backward_sparse he _ hn h.rate (box_sparse he h.rate hw h.size h.fields h.source),
    Rim.imp he h.rim ?_⟩
  intro i hi
  exact backward_held he _ hn h.rate i (box_held he h.rate hw i h.gap hi.1 hi.2.1 hi.2.2)

theorem Guarded.away (h : Guarded he S I r m d v a) :
    Fields r m (awayField I v) a := by
  intro i
  unfold awayField
  split
  · rw [abs_zero]
    linarith only [h.fields i,abs_nonneg (v i)]
  exact h.fields i

theorem Guarded.control_bath (h : Guarded he S I r m d v a)
    (hw : Wins (bath he S I r v a) ψ) : Controlled he S I r m d ψ := by
  have hr := h.rate
  have hs := box_sparse he hr hw h.size h.away h.source
  refine ⟨hw.1,?_,Rim.imp he h.rim ?_⟩
  · intro i
    apply (hs i).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hr
  intro i hi
  have hv : awayField I v i = 0 := by simp [awayField,hi.1]
  have ht := box_held he hr hw i h.gap hv hi.2.1 hi.2.2
  exact le_trans ht (le_add_of_nonneg_right (by positivity))

def Joint {M : Type} [Fintype M] (F G : Operator M) (q : ℝ) :=
  (∀ φ : Ket M, mass φ = 1 → (ev φ G).re ≤ q) ∧
    ∃ φ : Ket M, mass φ = 1 ∧ (ev φ F).re = pressure F ∧ (ev φ G).re = q

theorem Guarded.reduced (h : Guarded he S I r m d v a)
    (hj : Joint (bath he S I r v a) (core he S I r v) p) :
    |pressure (box he S r v a) - (pressure (bath he S I r v a) + p)| ≤
      tolerance (contact he S I).card I.card m r d := by
  rw [abs_le]
  constructor
  · obtain ⟨φ,hn,hw,heq⟩ := hj.2
    have hx := (abs_le.mp (h.separate (h.control_bath (ψ:=φ) ⟨hn,hw⟩))).1
    have ht := (box_peak he S r v a).test ((act_norm
      (forward_gate he (contact he S I) r) φ).trans hn)
    rw [hw,heq] at hx
    linarith only [hx,ht]
  obtain ⟨φ,hw⟩ := wins_box he S r v a
  obtain ⟨χ,hn,hb⟩ := backward_state he (contact he S I) r hw.1
  rw [← hb] at hw
  have hx := (abs_le.mp (h.separate (h.control_back hn hw))).2
  have ht : (ev χ (bath he S I r v a)).re ≤ pressure (bath he S I r v a) :=
    (box_peak ..).test hn
  rw [hw.2] at hx
  linarith only [hx,ht,hj.1 χ hn]

end LocalTurn
end Hubbard
