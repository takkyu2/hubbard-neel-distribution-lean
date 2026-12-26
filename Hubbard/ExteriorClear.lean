module

public import Hubbard.ReadyLeft
public import Hubbard.ClearEnds
public import Hubbard.AtomicLayers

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

theorem Ready.insert (h : Ready Λ K₀ Ω T W) (ha : Patch ω Λ Ω A)
    (hp : i ∈ Halo.grow Y n) (hy : Halo.grow Y (n+q) ⊆ Ω) :
    ∃ U : ℝ → 𝒪 →L[ℝ] ℝ,
      Insertion he ω i U (fun _ _ => 0) T r e 0 24 q ∧
      ∀ B, U T B = W (A*B) := by
  obtain ⟨U,heq,hb,hg⟩ := h _ ha
  refine ⟨U,⟨?_,by simp,?_⟩,heq⟩
  · intro w hw s hs
    rw [abs_of_pos (by norm_num : (0:ℝ)<24)]
    exact hb s hs ((nested_grow (he:=he) he ω hp w).mono ((Halo.grow_mono Y
      (Nat.add_le_add_left hw n)).trans hy))
  · intro w hw s hs
    rw [add_zero]
    have hn := Near.spend (nested_grow (he:=he) he ω hp w)
    exact hg s hs _ (hn.mono ((Halo.grow_mono Y (by omega)).trans hy))
      ((hn.generator he r 1 e).mono ((Halo.grow_mono Y (by omega)).trans hy))

theorem Ready.follow (h : Ready Λ K₀ Ω T W) (hp : i ∈ Halo.grow Y n)
    (hy : Halo.grow Y (n+q) ⊆ Ω) (ha : Patch ω Λ (Halo.grow Y n) A) :
    ∃ U : ℝ → 𝒪 →L[ℝ] ℝ,
      Insertion he ω i U (fun _ _ => 0) T r e 0 24 q ∧
      ∀ B, U T B = W (A * ((lower ω i)ᴴ * B)) := by
  have hsub := (Halo.grow_mono Y (Nat.le_add_right n q)).trans hy
  have hf := (Charge.Circuit.lowering (o:=ω) (G:=Λ) hp).adjoint.patch
  have hk : Patch ω Λ (Halo.grow Y n) (A*(lower ω i)ᴴ) := by
    obtain ⟨k,hk⟩ := ha.price
    obtain ⟨l,hl⟩ := hf.price
    exact ⟨ha.parity.product hf.parity,k+l,by simpa using hk.mul hl⟩
  simpa only [mul_assoc] using h.insert (hk.mono hsub) hp hy

theorem Ready.clears (h : Ready Λ K₀ Ω T W) (ht : 0 ≤ T) (hr : |r| * price 24 q ≤ 1/8)
    (hy : Halo.grow Y (n+q) ⊆ Ω) :
    Clears he ω (Halo.grow Y n) T r (Charge.loss T r q) q W :=
  Clears.of_insertion ht hr (fun _ hp _ _ hB => h.follow hp hy hB.patch)

end Hubbard.Electron.Record.Branch.Exterior
