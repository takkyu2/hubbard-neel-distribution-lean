module

public import Hubbard.Endpoints
public import Hubbard.Successive

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard.Problem

/-- Fix the volume in each row. Neither the mode ordering nor even the rate
of approach to zero needs to agree between the rows. -/
theorem coupling_first {s : ℕ → ℕ → Instance} {L : ℕ → ℕ} (hl : Tendsto L atTop atTop)
    (hv : ∀ n m, (s n m).side = L n)
    (hr : ∀ n, Tendsto (fun m => (s n m).ratio) atTop (𝓝 0)) :
    Successive (fun n m => (s n m).qV) (R^2) ∧
    Successive (fun n m => (s n m).pV) (2*R^2/3) ∧
    ∀ a, UnitAxis a → ∀ k, Successive (fun n m => (s n m).repMoment a k) (unifMoment R k) := by
  have h : Rows (fun n m => (s n m).sample) (fun n => (s n 0).L) := by
    refine ⟨fun n m => ?_,tendsto_atTop.2 fun k => ?_,hr⟩
    · exact Nat.add_right_cancel ((hv n m).trans (hv n 0).symm)
    filter_upwards [hl.eventually (eventually_ge_atTop (k+3))] with n hn
    rw [← hv n 0] at hn
    exact Nat.add_le_add_iff_right.mp hn
  simp_rw [Instance.q_eq,Instance.p_eq]
  refine ⟨h.successive_q,h.successive_p (fun n m => (s n m).negative),?_⟩
  intro a ha k
  simp_rw [Instance.rep_eq,Sample.component_eq _ ha]
  exact h.successive k

theorem array_exists {X Y : Type} (L : X → ℕ) (he : ∀ x, Even (L x+3))
    (t u : Y → ℝ) (ht : ∀ y, 0 < t y) (hu : ∀ y, 0 < u y) :
    ∃ s : X → Y → Instance, (∀ x y, (s x y).side = L x + 3) ∧
      (∀ x y, (s x y).ratio = t y / u y) := by
  let o := fun x => Electron.spinOrder (XY.Site (L x))
  have h (x : X) (y : Y) : ∃ i : Instance, i.side = L x+3 ∧ i.ratio = t y / u y := by
    obtain ⟨v,hv⟩ := Electron.ground_exists (o x) (Electron.squareBox (he x)) (t y) (u y)
    obtain ⟨w,hw⟩ := Electron.ground_exists (o x) (Electron.squareBox (he x)) (t y) (-u y)
    exact ⟨⟨L x,he x,o x,t y,u y,ht y,hu y,v,w,hv,hw⟩,rfl,rfl⟩
  choose s hs hr using h
  exact ⟨s,hs,hr⟩

end Hubbard.Problem
