module

public import Hubbard.ProbeSum

@[expose] public section
noncomputable section
open Classical Set Filter Topology
namespace Hubbard.ChargeFlow

variable {q n k N : ℕ} {T P r u : ℝ}


variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Tree I} {f : I → ℝ → ℝ → E}


variable {𝓑 𝓕 : ℕ → Set (ℝ → E)} {a b : ℝ → E}

/-- A contribution at the endpoint of an auxiliary interval. Every positive
mode has at least one edge. Its terminal value belongs, after normalization,
to the family with the corresponding increment in degree. -/
def Branch (𝓑 : ℕ → Set (ℝ → E)) (N : ℕ) (T P r : ℝ) (k : ℕ) (a : ℝ → E) : Prop :=
  ∃ (I : Type) (D : Tree I) (i : I) (f : I → ℝ → ℝ → E),
  D.degree i = 0 ∧ D.mode i < 0 ∧ D.weight i = 1 ∧ D.Cost (N+1) P ∧
  (∀ t ∈ Icc 0 1, D.Runs T r 0 (N+1) (fun j => f j t) (fun _ _ => 0)) ∧
  (∀ t ∈ Icc 0 1, a t = f i t T) ∧
  ∀ j, 0 ≤ D.mode j → k + D.degree j ≤ N →
    0 < D.degree j ∧ ∃ v ∈ 𝓑 (k + D.degree j),
      ∀ t ∈ Icc 0 1, f j t T = D.weight j • v t

def Controls (𝓑 : ℕ → Set (ℝ → E)) (k : ℕ) (p : Probe n) :=
  ∀ a ∈ 𝓑 k, ‖p.read a‖ ≤ room n k

omit [CompleteSpace E] in
theorem Probe.read_congr {p : Probe n} (h : ∀ t ∈ Icc 0 1, a t = b t) :
    p.read a = p.read b :=
  Finset.sum_congr rfl fun i _ => congrArg (p.coef i • ·) (h _ (p.inside i))

theorem Branch.bound (h : Branch 𝓑 N T P r k a) (hb : Budget N T P r u)
    (hn : n ≤ N) (p : Probe n)
    (ih : ∀ m, k < m → m ≤ N → Controls 𝓑 m p) :
    ‖p.read a‖ ≤ 16*(|r| * P)*room n k := by
  obtain ⟨J,D,i,f,hi,hg,hw,hc,hf,ha,he⟩ := h
  have hu := gather p hf
  have ht : ∀ j, D.degree j ≤ N+1 → 0 ≤ D.mode j →
      ‖blend p f j T‖ ≤ room n k * 2^D.degree j * D.weight j := by
    intro j hj hd
    rw [← room_step]
    by_cases hs : k + D.degree j ≤ N
    · obtain ⟨hp,v,hv,hg⟩ := he j hd hs
      have hm := ih _ (by omega) hs v hv
      rw [blend,Probe.read_congr hg,Probe.scale,norm_smul,Real.norm_of_nonneg (D.nonneg j),
        mul_comm (room ..)]
      exact mul_le_mul_of_nonneg_left hm (D.nonneg _)
    exact (hu.bounded j hj T ⟨hb.buffer,le_rfl⟩).trans
      (le_mul_of_one_le_left (D.nonneg _) (room_large (by omega)))
  rw [Probe.read_congr ha]
  have hh := hu.low_mode hc hb.price (by linarith [hb.small]) hb.buffer
    (room_pos n k).le ht hi hg
  rw [hw,one_mul] at hh
  exact hh.trans (hb.estimate hn k)

/-- A bounded signal is either the sum of two odd branches or its
derivative is a linear combination of such signals at the next degree. -/
structure Hierarchy (𝓑 𝓕 : ℕ → Set (ℝ → E)) (N : ℕ) (T P r u : ℝ) : Prop where
  bounded : ∀ k ≤ N, ∀ a ∈ 𝓑 k, ∀ t ∈ Icc 0 1, ‖a t‖ ≤ 1
  split : ∀ k ≤ N, ∀ a ∈ 𝓕 k,
    ∃ f g, Branch 𝓑 N T P r k f ∧ Branch 𝓑 N T P r k g ∧
      ∀ t ∈ Icc 0 1, a t = f t + g t
  motion : ∀ k < N, ∀ a ∈ 𝓑 k, a ∈ 𝓕 k ∨
    ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (v : J → ℝ → E),
      (∀ j, v j ∈ 𝓕 (k+1)) ∧ (∑ j, |c j|) ≤ u*(|r| * P) ∧
      ∀ t ∈ Icc 0 1, HasDerivAt a (∑ j, c j • v j t) t

theorem Hierarchy.flip (H : Hierarchy 𝓑 𝓕 N T P r u)
    (hb : Budget N T P r u) (hn : n ≤ N) (hk : k ≤ N) (p : Probe n)
    (ih : ∀ m, k < m → m ≤ N → Controls 𝓑 m p) (ha : a ∈ 𝓕 k) :
    ‖p.read a‖ ≤ 32*(|r| * P)*room n k := by
  obtain ⟨f,g,hf,hg,he⟩ := H.split k hk a ha
  rw [Probe.read_congr he,Probe.plus]
  exact (norm_add_le ..).trans ((add_le_add (hf.bound hb hn p ih)
    (hg.bound hb hn p ih)).trans_eq (by ring))

end Hubbard.ChargeFlow
