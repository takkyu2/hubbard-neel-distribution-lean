module

public import Hubbard.EndpointRate
public import Hubbard.Drift
public import Hubbard.SpinEdge

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


open Support
variable {i : X} {S : Finset X}
open ChargeFlow
variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {r e T P u : ℝ} {m N n l : ℕ} {B₀ : Operator (Site L)} {F : Finset (Site L)}
local notation "Λ" => squareBox he

open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : ℝ → Operator (Site L) →L[ℝ] E} {p : Site L} {f : ℝ → E}

open scoped ComplexOrder
variable {s t : ℝ}
local notation "H₀" => K he ω r e



theorem Stage.recover (h : Stage he ω W m N T r e u)
    (hb : Budget N T P r u) (hp : price 24 (N+1) ≤ P) (hm : 32*((m+2*N:ℕ):ℝ) ≤ P)
    (hn : 1 ≤ N) (hB : Test ω m B₀) (ha : Aligned B₀) :
    ‖W 0 (u • bracket H₀ B₀) - Grid.estimate N (fun t => W t B₀)‖ ≤
      Grid.count N * (1/2^N) := by
  exact Grid.recover (f:=fun z => W z B₀) (g:=fun z => W z (u • bracket H₀ B₀))
    (h.evolve 0 hn B₀ (by simpa using hB) ha) (h.rate hb hp hm hn hB ha)

theorem Stage.detect (h : Stage he ω W m N T r e u)
    (hb : Budget N T P r u) (hp : price 24 (N+1) ≤ P) (hm : 32*((m+2*N:ℕ):ℝ) ≤ P)
    (hn : 1 ≤ N) (hB : Test ω m B₀) (ha : Aligned B₀)
    {c : ℝ} (hc : ∀ t ∈ Icc 0 1, ‖W t B₀‖ ≤ c) :
    ‖W 0 (u • bracket H₀ B₀)‖ ≤ Grid.count N * (1/2^N) + Grid.fee N * c := by
  exact (norm_le_norm_sub_add ..).trans
    (add_le_add (h.recover hb hp hm hn hB ha) (Grid.estimate_bound N hc))



theorem proj_test (i : X) (a : Bool) : Test o 1 (Record.single o i a) :=
  ⟨fun j => Or.inl (proj_aligned o i a j),proj_norm o i a,
    {i},by simp,single_site o (by simp) a⟩

theorem drift_start (A B : Operator X) (s t u : ℝ) :
    drift A s t u 0 B = surround A (s+u) t B := by
  rw [drift_eq,mul_zero,sub_zero,add_zero]
  rfl

theorem sample_spin (hk : (H₀).PosSemidef)
    (hb : Budget N T P r u) (hp : price 24 (N+1) ≤ P) (hm : 32*((m+2*N:ℕ):ℝ) ≤ P)
    (hn : 1 ≤ N) (hB : Test ω m B₀) (ha : Aligned B₀)
    (hT : Real.exp (-T/4) ≤ r^2) (hs : T ≤ s) (ht : T ≤ t)
    {D : Finset (Bond L)} (hD : around he ω B₀ D) :
    ‖(u*r^2) • surround H₀ (s+u) t (bracket (spinGenerator he ω) B₀) -
      Grid.estimate N (fun z => drift H₀ s t u z B₀)‖ ≤
    u*(1200000000*(D.card:ℝ)*|r|^3*‖B₀‖) + Grid.count N * (1/2^N) := by
  have H := drift_stage (m:=m) (N:=N) hk hb.buffer hs ht hb.slow
  have hq := H.recover hb hp hm hn hB ha
  rw [drift_start,map_smul] at hq
  have hr : |r| * price 24 2 ≤ 1/8 := by
    have h₁ : price 24 2 ≤ price 24 (N+1) := by
      unfold price
      gcongr
      omega
    exact (mul_le_mul_of_nonneg_left (h₁.trans hp) (abs_nonneg _)).trans
      (hb.small.trans (by norm_num))
  have hc := cubic hD ha hk hb.buffer hr hT (hs.trans (le_add_of_nonneg_right hb.slow)) ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ hq)
  rw [norm_sub_rev,mul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg hb.slow]
  apply mul_le_mul_of_nonneg_left _ hb.slow
  have hh : bracket (spinGenerator he ω) B₀ = -bracket (Exchange.sum Λ (unperturbed ω)) B₀ :=
    by rw [spinGenerator,bracket,bracket,neg_mul,mul_neg];abel
  rw [hh,map_neg,smul_neg,sub_neg_eq_add,← map_smul,← map_add]
  exact hc


end Charge
end Hubbard.Electron
