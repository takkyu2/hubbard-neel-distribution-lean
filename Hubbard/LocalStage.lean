module

public import Hubbard.LocalBranch
public import Hubbard.SampleRate

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
open Mask
variable {o} {G : Lattice X} {d m n : ℕ}

variable {b b' c : ℝ}

open ChargeFlow Support
variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {Y Ω : Finset (Site L)} {V : Operator (Site L)} {p : Site L}
local notation "Λ" => squareBox he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {W : Operator (Site L) →L[ℝ] E} {T r e R J : ℝ} {q : ℕ}

variable {δ : ℝ}

variable {a : Bond L} {x₀ y₀ : Site L}

open Set
variable {N : ℕ} {u P : ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] E}
local notation "H₀" => K he ω r e
local notation "Hs" => spinGenerator he ω

variable {v t : ℝ} {f g : ℝ → E}

variable {U : Operator (Site L)} {l j₀ : ℕ}
  {F : ℝ → Operator (Site L) →L[ℝ] Operator (Site L) →L[ℝ] E}

variable {M : Operator (Site L)} {D : Finset (Site L)}


theorem LocalStage.rate (h : LocalStage he ω (Halo.grow Y (n+N)) Z N T r e u)
    (hb : Budget N T P r u) (hp : price 24 (N+1) ≤ P) (hm : 32*((Halo.grow Y (n+N)).card:ℝ) ≤ P)
    (hn : 1 ≤ N) (hB : Patch ω Λ (Halo.grow Y n) V) (ha : Aligned V) (q : Probe N) :
    ‖q.read (fun t => Z t (u • bracket (K he ω r e) V))‖ ≤ 1/2^N := by
  have H := h.hierarchy hb.slow hp hm
  have hp' : 32*((Halo.grow Y n).card:ℝ) ≤ P := by
    have := Finset.card_le_card (Halo.grow_mono Y (Nat.le_add_right n N))
    exact le_trans (by gcongr) hm
  obtain ⟨J,hJ,c,v,hv,hc,hd⟩ := hB.expand ha r e u P hb.slow hp'
  have hj (j : J) : ‖q.read (fun t => Z t (v j))‖ ≤ 32*(|r| * P)*room N 1 := by
    apply H.flip hb le_rfl hn q (fun l _ hl => H.measure hb le_rfl hl q)
    exact ⟨v j,hv j,rfl⟩
  simp only [hd,map_sum,map_smul]
  rw [q.sum Finset.univ (fun j t => c j • Z t (v j))]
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




theorem LocalStage.sample_rate (h : LocalStage he ω (Halo.grow Y (n+N)) Z N T r e u) :
    SampleRate he ω Y n N T r e u Z := by
  intro P hb hp hm hn d B hB hA
  have hP : 32*((Halo.grow Y (n+N)).card:ℝ) ≤ P := by
    refine le_trans ?_ hm
    gcongr
    omega
  exact Grid.recover (f:=fun z => Z z B) (g:=fun z => Z z (u • bracket H₀ B))
    (h.evolve B (hB.patch.mono (Halo.grow_mono _ (Nat.le_add_right ..))) hA)
    (h.rate hb hp hP hn hB.patch hA)


end Charge
end Hubbard.Electron
