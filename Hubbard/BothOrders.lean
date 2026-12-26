module

public import Hubbard.JointFilter

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard.Problem

variable {X Y : Type} {l₁ : Filter X} {l₂ : Filter Y} {u : X → Y → Instance}

/-- Either order, including the case in which an inner ordinary limit is unknown. -/
def IteratedBounds (l₁ : Filter X) (l₂ : Filter Y) (F : X → Y → ℝ) (r : ℝ) : Prop :=
  (Tendsto (fun x => liminf (F x) l₂) l₁ (𝓝 r) ∧
    Tendsto (fun x => limsup (F x) l₂) l₁ (𝓝 r)) ∧
  (Tendsto (fun y => liminf (fun x => F x y) l₁) l₂ (𝓝 r) ∧
    Tendsto (fun y => limsup (fun x => F x y) l₁) l₂ (𝓝 r))

theorem orders [l₁.NeBot] [l₂.NeBot] (h : Regime (l₁ ×ˢ l₂) (Function.uncurry u)) :
    IteratedBounds l₁ l₂ (fun x y => (u x y).qV) (R^2) ∧
    IteratedBounds l₁ l₂ (fun x y => (u x y).pV) (2*R^2/3) :=
  ⟨both_orders (f := fun x y => (u x y).qV) h.scalars.1,
    both_orders (f := fun x y => (u x y).pV) h.scalars.2⟩

theorem independent_axes {L : X → ℕ} {r : Y → ℝ} (hL : Tendsto L l₁ atTop)
    (hr : Tendsto r l₂ (𝓝 0)) (hside : ∀ x y, (u x y).side = L x)
    (hratio : ∀ x y, (u x y).ratio = r y) :
    Regime (l₁ ×ˢ l₂) (Function.uncurry u) := by
  constructor
  · simp only [Function.uncurry,hside]
    exact hL.comp tendsto_fst
  simp only [Function.uncurry,hratio]
  exact hr.comp tendsto_snd

theorem independent_orders [l₁.NeBot] [l₂.NeBot]
    {L : X → ℕ} {r : Y → ℝ} (hL : Tendsto L l₁ atTop)
    (hr : Tendsto r l₂ (𝓝 0)) (hside : ∀ x y, (u x y).side = L x)
    (hratio : ∀ x y, (u x y).ratio = r y) :
    IteratedBounds l₁ l₂ (fun x y => (u x y).qV) (R^2) ∧
    IteratedBounds l₁ l₂ (fun x y => (u x y).pV) (2*R^2/3) :=
  orders (independent_axes hL hr hside hratio)

end Hubbard.Problem
