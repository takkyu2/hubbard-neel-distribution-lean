module

public import Hubbard.ShortSupport
public import Hubbard.DeepCurrent

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding price single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Hubbard.Electron.Record.Branch.Exterior
open Fermion Charge Exchange ChargeFlow Support Signal Set
variable {I : Type} [Fintype I]
variable {L : ℕ} {he : Even (L+3)} {Y Ω : Finset (Site L)}
    {r e T J v t u s R δ c : ℝ} {n d k m q N : ℕ}
local notation "Λ" => squareBox he
local notation "ω" => spinOrder (Site L)
local notation "K₀" => K he ω r e
local notation "𝒪" => Operator (Site L)
variable {D : Exterior (squareBox he) (K he (spinOrder (Site L)) r e) Ω I}
    {W : Operator (Site L) →L[ℝ] ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] ℝ}
    {i j : Site L} {A B : Operator (Site L)}

variable {p a b f : Stamp} {J₀ J₁ J₂ : Sheet I (Site L)}
    {l h' : ℝ → Sheet I (Site L)} {x : ℂ} {U V : I × Face → Operator (Site L)}

variable {τ : Timing} {β : ℝ}

theorem FrameAt.masked (h : FrameAt D τ J₀ J₁) (z : Feasible he Y τ r β D.gap)
    (hy : Halo.grow Y (padding τ) ⊆ Ω) (hh : (K₀)ᴴ = K₀)
    (hx : ‖x‖ ≤ 1) (hw : Current.Walk Λ (↑Y) i j n)
    (hA : Mask.Product Y A) (hB : Mask.Product Y B) :
    ‖atGap D.z D.size D.ℓ J₀ J₁ (part x (A * Current.twist ω i j * B))‖ ≤
      (2*τ.scale)^n * β := by
  rw [atGap_part,mul_pow,mul_assoc ((2:ℝ)^n)]
  have hp := (((Circuit.mask hA).spend.mul (travel_current (o:=ω) hw)).mul
    (Circuit.mask hB).spend)
  simp only [Nat.zero_add,Nat.add_zero,one_mul,mul_one] at hp
  have h₀ := zero_le_one.trans z.weight
  have h₁ := z.base
  have h₃ := hp.norm_map (D.eval x (developed J₀ 0) (developed J₁ 0)).toLinearMap
    (show 0 ≤ τ.scale^n * β by positivity) fun k hkn _ hg =>
      (circuit (h.live hx) z hy hh hg).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ z.weight hkn) h₁)
  exact h₃

theorem FrameAt.short (h : FrameAt D τ J₀ J₁) (z : Feasible he Y τ r β D.gap)
    (hy : Halo.grow Y (padding τ) ⊆ Ω) (hh : (K₀)ᴴ = K₀)
    (hA : ShortSum Λ Y d A R) :
    ‖atGap D.z D.size D.ℓ J₀ J₁ A‖ ≤ R * ((2*τ.scale)^d * β) := by
  have ht : 1 ≤ 2*τ.scale := by linarith [z.weight]
  have hb := z.base
  refine hA.bound (by have := z.weight;positivity) ?_
  intro n i j A B x hx hw hn ha hB
  exact (h.masked z hy hh hx hw ha hB).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hn) hb)

end Hubbard.Electron.Record.Branch.Exterior
