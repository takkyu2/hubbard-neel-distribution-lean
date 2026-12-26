module

public import Hubbard.JointMaximum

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

variable {X : Type} [Fintype X] {f : X ↪ Site L} {V : Operator (Site L)}

variable {i : Site L}

theorem letter_source (hi : i ∈ I) (b : Bool) (v a : Y → ℝ) (ha : ∀ j ∈ I, a j = 0)
    (j : Y) : Commute (liftLetter Γ ω i b) (source he (awayField I v) a j) := by
  by_cases h : j ∈ I
  · rw [source,awayField,ite_eq_left h,ha j h]
    simp
  have hh : j ∉ ({i} : Finset Y) := by simpa using show j ≠ i from ne_of_mem_of_not_mem hi h |>.symm
  have hb (s t : Bool) := up_support he i b j j s t hh hh
  exact (((hb true true).sub_right (hb false false)).smul_right _).add_right
    ((((hb true false).add_right (hb false true)).smul_right _).smul_right _)

theorem letter_bath (hi : i ∈ I) (b : Bool) (S : Finset (Bond L)) (r : ℝ) (v a : Y → ℝ)
    (ha : ∀ j ∈ I, a j = 0) :
    Commute (liftLetter Γ ω i b) (bath he S I r v a) := by
  rw [bath,box_form]
  apply Commute.add_right _ (Commute.sum_right _ _ _ (fun j _ => letter_source he hi b v a ha j))
  apply Commute.sub_right
  · apply Commute.smul_right
    apply Commute.sum_right
    intro e h
    have hz := untouched he h
    have hl : e.1 ∉ ({i} : Finset Y) :=
      fun h => hz.1 ((Finset.mem_singleton.mp h).symm ▸ hi)
    have hr : tip Γ e ∉ ({i} : Finset Y) :=
      fun h => hz.2 ((Finset.mem_singleton.mp h).symm ▸ hi)
    have hj := up_support he i b
    exact Commute.sum_right _ _ _ (fun s _ =>
      (hj _ _ s s hl hr).add_right (hj _ _ s s hr hl))
  exact (Commute.sum_right _ _ _ (fun j _ => (up_bad he i j b).symm)).smul_right _

def innerMap (f : X ↪ Site L) := f.trans (Electron.up (Site L))

theorem joint_of_play (hV : Decode Γ ω V) (hI : ∀ x, f x ∈ I) (S : Finset (Bond L))
    {T : Op X} (ht : T.IsHermitian) (r : ℝ) (v a : Y → ℝ) (ha : ∀ j ∈ I, a j = 0) :
    Joint (bath he S I r v a) (play (innerMap f) V T) (best T) := by
  apply (highest_best ht).joint (f:=innerMap f) hV.unit
    (box_peak he (S \ contact he S I) r (awayField I v) a)
  intro x b
  change Commute (act V (ladder (Electron.up Y (f x)) b)) _
  rw [hV.letters]
  exact letter_bath he (hI x) b S r v a ha

theorem Guarded.of_play {he : Even (L+3)} (h : Guarded he S I r m d v a)
    (hV : Decode (squareBox he) ω V) (hI : ∀ x, f x ∈ I)
    {T : Op X} (ht : T.IsHermitian) (hk : core he S I r v = play (innerMap f) V T) :
    |pressure (box he S r v a) - (pressure (bath he S I r v a) + best T)| ≤
      tolerance (contact he S I).card I.card m r d := by
  apply h.reduced
  rw [hk]
  exact joint_of_play he hV hI S ht r v a h.inside

end LocalTurn
end Hubbard
