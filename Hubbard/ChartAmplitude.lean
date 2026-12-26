module

public import Hubbard.RankIntervals

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass.Scaling
open Electron Electron.Readout Rotations Record Trig Weave Flux Cascade
variable {c C x b y z m h σ δ η α β u v w d t : ℝ}
    {i j k l a r n H N L p : ℕ} {A : Stage} {B : Allowance} {P : Atlas}
    {F : Finset Plane}

theorem Tall.overlap (hr : Tall r) (ht : Tall (mainRank r)) :
    mainRank (mainRank r) ≤ lowerRank r := by
  have hh := ht.main
  have hp := hr.deep
  unfold mainRank lowerRank at *
  omega

def shrink (m : ℝ) := 1-m/64

/-- The allowed chart error is constant in the initial region. Above it,
each use of the primary window costs one contraction factor. -/
def amplitude (m t : ℝ) (H r : ℕ) : ℝ :=
  if _g : H < r ∧ mainRank r < r then
    shrink m * amplitude m t H (mainRank r)
  else t
termination_by r
decreasing_by exact _g.2

theorem amplitude_seed (hr : r ≤ H) : amplitude m t H r = t := by
  rw [amplitude,dite_eq_right (by omega)]

theorem shrink_bounds (hm : 0 < m) (hu : m ≤ 1) :
    1/2 ≤ shrink m ∧ shrink m < 1 :=
  by unfold shrink;constructor <;> linarith

theorem amplitude_bounds (hm : 0 < m) (hu : m ≤ 1) (ht : 0 < t) (H r : ℕ) :
    0 < amplitude m t H r ∧ amplitude m t H r ≤ t := by
  obtain ⟨h₁,h₂⟩ := shrink_bounds hm hu
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rw [amplitude]
    split
    · rename_i g
      obtain ⟨hp,hq⟩ := ih _ g.2
      exact ⟨mul_pos (by linarith only [h₁]) hp,
        (mul_le_of_le_one_left hp.le h₂.le).trans hq⟩
    exact ⟨ht,le_rfl⟩

def Enough (H : ℕ) := ∀ j, H < j → Tall j

theorem enough_at : ∀ᶠ H : ℕ in atTop, Enough H := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 tall
  filter_upwards [eventually_ge_atTop a] with H hH
  exact fun j hj => ha j (by omega)

theorem Tall.lt (hr : Tall r) : mainRank r < r := by
  have := hr.main
  have := hr.two
  omega

theorem amplitude_next (hH : Enough H) (hr : H < r) :
    amplitude m t H r = shrink m * amplitude m t H (mainRank r) := by
  rw [amplitude,dite_eq_left ⟨hr,(hH r hr).lt⟩]

theorem amplitude_mono (hm : 0 < m) (hu : m ≤ 1) (ht : 0 < t) (hH : Enough H) :
    Antitone (amplitude m t H) := by
  intro i j hij
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    rcases le_or_gt i H with h|h
    · rw [amplitude_seed h]
      exact (amplitude_bounds hm hu ht _ _).2
    have hj := h.trans_le hij
    rw [amplitude_next hH hj,amplitude_next hH h]
    exact mul_le_mul_of_nonneg_left (ih _ (hH j hj).lt (mainRank_mono hij))
      ((show (0:ℝ) ≤ 1/2 by norm_num).trans (shrink_bounds hm hu).1)

end Hubbard.Compass.Scaling
