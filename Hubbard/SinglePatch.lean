module

public import Hubbard.TileTransport

@[expose] public section
noncomputable section
open Classical Filter Topology XY
namespace Hubbard
open Electron Electron.Exchange
namespace LocalTurn
namespace Patch
variable {L R T : ℕ} (he : Even (L+3))
local notation "Y" => Site L
local notation "Γ" => squareBox he
variable {x y z : Site L}

variable {L' : ℕ} {he' : Even (L'+3)} {x' : Site L'}
  {X : Type} [Fintype X] {I A : Finset (Site L)} {J : Finset (Site L')}
  {s : X → ℝ} {D : X → X → Bool → Prop} {f : X ↪ Site L} {g : X ↪ Site L'}
  {h : Site L → ℝ} {u : Site L' → ℝ} {c m : ℝ}
variable {he}

open Transverse
variable {r : ℝ} {n : ℕ} {w : Site L → ℝ}

def patchCost (L' T : ℕ) (m r : ℝ) (n : ℕ) :=
  2*compareCost m (area T) 100 r n + refCost L' m*r

theorem patch_change (ht : 0 < T) (hL : Wide L (2*T)) (hL' : Wide L' (2*T))
    (he' : Even (L'+3))
    (hm : 0 ≤ m) (hr : 0 < r) (hn : gap n * (area T)^3 ≤ 1)
    (hu : ∀ i, |h i| ≤ m) (hw : ∀ i, |w i| ≤ m)
    (hc : Tile.Charged he (Halo.box x T) h c)
    (hz : ∀ i ∈ Halo.box x (2*T+1), w i = 0) :
    Transverse.variation Γ r 1 (scaled r (w + staggerField h)) (scaled r w) 0 ≤
      r^2 * (c + patchCost L' T m r n) := by
  obtain ⟨y,hy⟩ := other_center he' x
  let F := place x hL
  let G := place y hL'
  have tf := chart he x hL
  have tg := chart he' y hL'
  rw [hy] at tg
  let h' := pull G F h
  have hg : Budget he' h' c := transport tf tg (fun _ hi => Halo.mono hi (by omega))
    (fun i hi b => Halo.mono (Halo.triangle hi (Halo.next he i b)) (by omega)) hc
  have h₁ := shield he x ht hm (load_sum hm hu hw hc.1 hz) hw
    (fun i hi => by simp [staggerField,hc.1 i hi]) hz
  have hu' : ∀ i, |h' i| ≤ m := pull_bound tg F hm hu
  have hv' (i : Site L') (hi : i ∉ Halo.box y T) : staggerField h' i = 0 := by
    have hh : h' i = 0 := pull_zero (by omega : T ≤ 2*T) hc.1 _ hi
    rw [staggerField,hh,mul_zero,zero_div]
  have h₂ := shield he' y ht hm (source_le hm hu') (w:=0)
    (fun _ => by simpa using hm) hv' (fun _ _ => rfl)
  have hw' (p : Region (2*T)) : w (F p) = 0 :=
    hz _ (Halo.mono (tf.mem p) (by omega))
  have hv (p : Region (2*T)) : (w+staggerField h) (F p) = staggerField h' (G p) := by
    have hs : Torus.sign (F p) = Torus.sign (G p) := (tf.sign p).trans (tg.sign p).symm
    rw [Pi.add_apply,hw',zero_add,staggerField,staggerField,hs,show h' (G p) = _ from pull_on G F h p]
  have hp := (abs_le.mp (h₁.reference h₂ hr hn tf tg hv hw')).2
  rw [patchCost]
  linarith only [hp,mul_le_mul_of_nonneg_left (ref_gaussian he' hg) (sq_nonneg r)]

def steps (T : ℕ) := ⌈Real.log ((area T)^3)⌉₊
def refSide (T : ℕ) := 8*T+1

theorem enough (ht : 0 < T) : gap (steps T) * (area T)^3 ≤ 1 := by
  have hp : 0 < (area T)^3 := by unfold area; positivity
  have hn : Real.log ((area T)^3) ≤ (steps T:ℝ) := Nat.le_ceil _
  rw [gap,← Real.exp_log hp,← Real.exp_add,Real.exp_le_one_iff]
  linarith

theorem ref_wide (T : ℕ) : Wide (refSide T) (2*T) := by
  unfold Wide refSide
  omega

theorem ref_even (T : ℕ) : Even (refSide T+3) := ⟨4*T+2,by unfold refSide; omega⟩

def overhead (T : ℕ) (m r : ℝ) := patchCost (refSide T) T m r (steps T)

theorem single_change (ht : 0 < T) (hL : Wide L (2*T))
    (hm : 0 ≤ m) (hr : 0 < r) (hu : ∀ i, |h i| ≤ m) (hw : ∀ i, |w i| ≤ m)
    (hc : Tile.Charged he (Halo.box x T) h c)
    (hz : ∀ i ∈ Halo.box x (2*T+1), w i = 0) :
    Transverse.variation Γ r 1 (scaled r (w + staggerField h)) (scaled r w) 0 ≤
      r^2 * (c + overhead T m r) :=
  patch_change ht hL (ref_wide T) (ref_even T) hm hr (enough ht) hu hw hc hz

end Patch
end LocalTurn
end Hubbard
