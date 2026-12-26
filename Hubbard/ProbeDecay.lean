module

public import Hubbard.ModeBranch

@[expose] public section
noncomputable section
open Classical Set Filter Topology
namespace Hubbard.ChargeFlow

variable {q n k N : ℕ} {T P r u : ℝ}


variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Tree I} {f : I → ℝ → ℝ → E}


variable {𝓑 𝓕 : ℕ → Set (ℝ → E)} {a b : ℝ → E}


theorem Hierarchy.measure (H : Hierarchy 𝓑 𝓕 N T P r u)
    (hb : Budget N T P r u) (hn : n ≤ N) (hk : k ≤ N) (p : Probe n) :
    Controls 𝓑 k p := by
  generalize hm : N-k = m
  induction m using Nat.strong_induction_on generalizing k n with
  | ind m ih =>
    have step (l : ℕ) (hkl : k < l) (hl : l ≤ N) {s : ℕ} (hs : s ≤ N)
        (q : Probe s) : Controls 𝓑 l q :=
      ih (N-l) (by omega) hs hl q rfl
    intro a ha
    by_cases hnk : n ≤ k
    · exact (p.read_bound zero_le_one (H.bounded k hk a ha)).trans (room_large hnk)
    rcases H.motion k (by omega) a ha with hf|⟨J,hJ,c,v,hv,hc,hd⟩
    · exact (H.flip hb hn hk p (fun l hkl hl => step l hkl hl hn p) hf).trans (hb.pay n k)
    cases n with
    | zero => omega
    | succ n =>
      apply p.lift (g:=fun t => ∑ j, c j • v j t) hd
      intro q
      have hj (j : J) : ‖q.read (v j)‖ ≤ 32*(|r| * P)*room n (k+1) :=
        H.flip hb (by omega) (by omega) q (fun l _ hl => step l (by omega) hl (by omega) q)
          (hv j)
      rw [q.sum Finset.univ (fun j t => c j • v j t)]
      refine (norm_sum_le ..).trans ((Finset.sum_le_sum (g:=fun j => |c j| * (32*(|r| * P)*room n (k+1))) (fun j _ => ?_)).trans ?_)
      · rw [Probe.scale,norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hj j) (abs_nonneg _)
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right hc
        (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) hb.price))
          (room_pos ..).le)).trans (hb.spend ..)

theorem Hierarchy.residual (H : Hierarchy 𝓑 𝓕 N T P r u)
    (hb : Budget N T P r u) (ha : a ∈ 𝓑 0) (p : Probe N) :
    ‖p.read a‖ ≤ 1 / 2^N := by
  simpa only [room,pow_zero] using H.measure hb le_rfl (Nat.zero_le _) p a ha

end Hubbard.ChargeFlow
