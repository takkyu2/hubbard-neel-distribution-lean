module

public import Hubbard.OpenModes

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



omit [CompleteSpace E] in
theorem Stage.hierarchy (h : Stage he ω W m N T r e u)
    (hu : 0 ≤ u) (hp : price 24 (N+1) ≤ P) (hm : 32*((m+2*N:ℕ):ℝ) ≤ P) :
    Hierarchy (signals ω W m) (flipsAt ω W m) N T P r u := by
  constructor
  · rintro k hk _ ⟨B,hB,rfl⟩
    exact h.bound k hk B hB
  · rintro k hk _ ⟨B,⟨hB,i,hi,hs⟩,rfl⟩
    obtain ⟨ha,hb⟩ := h.openPair k hk B hB i hi hs
    refine ⟨_,_,ha.branch (m:=m) (l:=k) hp (hB.rightWord_ok hs Λ),
      hb.branch hp (hB.leftWord_ok hs Λ),?_⟩
    intro t _
    rw [← map_add,← separate hi ω Λ]
  rintro k hk _ ⟨B,hB,rfl⟩
  by_cases ha : Aligned B
  · right
    have hp' : 32*((m+2*k:ℕ):ℝ) ≤ P := by
      refine le_trans ?_ hm
      gcongr
    obtain ⟨J,hJ,c,v,hv,hc,hd⟩ := hB.expand ha he r e u P hu hp'
    refine ⟨J,hJ,c,fun j t => W t (v j),?_,hc,?_⟩
    · intro j
      refine ⟨v j,?_,rfl⟩
      rw [show m+2*(k+1) = m+2*k+2 by omega]
      exact hv j
    intro t ht
    have H := h.evolve k hk B hB ha t ht
    rw [hd,map_sum] at H
    simp only [map_smul] at H
    exact H
  exact Or.inl ⟨B,hB.fast ha,rfl⟩



theorem Stage.decay (h : Stage he ω W m N T r e u)
    (hb : Budget N T P r u) (hp : price 24 (N+1) ≤ P) (hm : 32*((m+2*N:ℕ):ℝ) ≤ P)
    (hB : Test ω m B₀) (q : Probe N) :
    ‖q.read (fun t => W t B₀)‖ ≤ 1/2^N := by
  have h0 : Test ω (m+2*0) B₀ := by simpa using hB
  exact (h.hierarchy hb.slow hp hm).residual hb ⟨B₀,h0,rfl⟩ q

theorem Stage.rate (h : Stage he ω W m N T r e u)
    (hb : Budget N T P r u) (hp : price 24 (N+1) ≤ P) (hm : 32*((m+2*N:ℕ):ℝ) ≤ P)
    (hn : 1 ≤ N) (hB : Test ω m B₀) (ha : Aligned B₀) (q : Probe N) :
    ‖q.read (fun t => W t (u • bracket (K he ω r e) B₀))‖ ≤ 1/2^N := by
  have H := h.hierarchy hb.slow hp hm
  have hp' : 32*(m:ℝ) ≤ P := le_trans (by gcongr;omega) hm
  obtain ⟨J,hJ,c,v,hv,hc,hd⟩ := hB.expand ha he r e u P hb.slow hp'
  have hj (j : J) : ‖q.read (fun t => W t (v j))‖ ≤ 32*(|r| * P)*room N 1 := by
    apply H.flip hb le_rfl hn q (fun l _ hl => H.measure hb le_rfl hl q)
    exact ⟨v j,by simpa using hv j,rfl⟩
  simp only [hd,map_sum,map_smul]
  rw [q.sum Finset.univ (fun j t => c j • W t (v j))]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum
    (g:=fun j => |c j| * (32*(|r| * P)*room N 1)) (fun j _ => ?_)).trans ?_)
  · rw [Probe.scale,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hj j) (abs_nonneg _)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) hb.price))
      (room_pos ..).le)).trans ?_
  have hh := hb.narrow
  rw [room,pow_one]
  field_simp
  nlinarith [hb.slow]


end Charge
end Hubbard.Electron
