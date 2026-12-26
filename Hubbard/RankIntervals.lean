module

public import Hubbard.BinaryMesh

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass.Scaling
open Electron Electron.Readout Rotations Record Trig Weave Flux Cascade
variable {c C x b y z m h σ δ η α β u v w d t : ℝ}
    {i j k l a r n H N L p : ℕ} {A : Stage} {B : Allowance} {P : Atlas}
    {F : Finset Plane}

def lowerRank (r : ℕ) := 98*depth r
def mainRank (r : ℕ) := 98*(depth r+1)
def bridgeRank (r : ℕ) := 170*depth r+1
def midRank (r : ℕ) := (8*r+99)/100
def splitRank (r : ℕ) := (94*r+99)/100
def thinRank (r : ℕ) := r-3000*depth r
def nearRank (r : ℕ) := r-175*depth r
def capRank (H r : ℕ) := if thinRank r ≤ H then thinRank r else nearRank r

theorem lowerRank_top : Tendsto lowerRank atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ (by decide : 0 < 98)) depth_top

theorem mainRank_mono : Monotone mainRank := by
  intro i j hij
  have := depth_mono hij
  unfold mainRank;omega

theorem mainRank_top : Tendsto mainRank atTop atTop :=
  tendsto_atTop_mono (fun r => by unfold lowerRank mainRank;omega) lowerRank_top

theorem mesh_over (k p : ℕ) : ∀ᶠ r : ℕ in atTop, k*depth r^p ≤ mesh r := by
  filter_upwards [depth_top.eventually (poly_power p k (by norm_num : (1:ℝ)<2))] with r hr
  unfold mesh
  exact_mod_cast hr

theorem mesh_le_rank (hr : 2 ≤ r) : mesh r ≤ r := by
  have h : mesh r^1 ≤ mesh r^100 :=
    Nat.pow_le_pow_right (mesh_pos _) (by decide)
  rw [pow_one] at h
  have := rank_low hr
  omega

structure Tall (r : ℕ) : Prop where
  two : 2 ≤ r
  deep : 200 ≤ depth r
  power : 1000000*depth r ≤ mesh r

theorem tall : ∀ᶠ r : ℕ in atTop, Tall r := by
  filter_upwards [eventually_ge_atTop 2,depth_top.eventually (eventually_ge_atTop 200),
    mesh_over 1000000 1] with r hr h₁ h₂
  exact ⟨hr,h₁,by simpa only [pow_one] using h₂⟩

theorem Tall.enough (hr : Tall r) : 1000000*depth r ≤ r :=
  hr.power.trans (mesh_le_rank hr.two)

theorem Tall.large (hr : Tall r) : Large (mesh r) :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hr.deep

theorem Tall.span (hr : Tall r) : bridgeRank r < mesh r := by
  have := hr.power; have := hr.deep
  unfold bridgeRank;omega

theorem Tall.main (hr : Tall r) : 2*mainRank r ≤ r := by
  have := hr.enough;have := hr.deep
  unfold mainRank;omega

theorem Tall.stretch (hr : Tall r) : 95*r ≤ 100*thinRank r := by
  have := hr.enough
  unfold thinRank;omega

theorem Tall.order (hr : Tall r) (H : ℕ) :
    lowerRank r ≤ mainRank r ∧ mainRank r ≤ bridgeRank r ∧
    bridgeRank r ≤ midRank r ∧ midRank r ≤ splitRank r ∧
    splitRank r ≤ thinRank r ∧ thinRank r ≤ capRank H r ∧ capRank H r < r := by
  have := hr.enough;have := hr.deep
  unfold lowerRank mainRank bridgeRank midRank splitRank capRank thinRank nearRank
  split <;> omega

end Hubbard.Compass.Scaling
