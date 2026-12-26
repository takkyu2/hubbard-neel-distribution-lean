module

public import Hubbard.WeightedSpin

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



/-- Only tests based at this particular set enter the observation.
The larger collar allows local motion in the presence of exterior fields. -/
def SampleRate (he : Even (L+3)) (ω : Ordering (Site L)) (Y : Finset (Site L))
    (n N : ℕ) (T r e u : ℝ) (Z : ℝ → Operator (Site L) →L[ℝ] E) : Prop :=
  ∀ P, Budget N T P r u → price 24 (N+1) ≤ P →
    32*(((Halo.grow Y (n+N)).card+2*N:ℕ):ℝ) ≤ P → 1 ≤ N →
    ∀ d B, Circuit ω (squareBox he) (Halo.grow Y n) d B → Aligned B →
    ‖Z 0 (u • bracket (K he ω r e) B) - Grid.estimate N (fun z => Z z B)‖ ≤
      Grid.count N * (1/2^N)

theorem Stage.sample_rate (h : Stage he ω Z (Halo.grow Y n).card N T r e u) :
    SampleRate he ω Y n N T r e u Z := by
  intro P hb hp hm hn d B hB hA
  have hS := Finset.card_le_card (Halo.grow_mono Y (Nat.le_add_right n N))
  exact h.recover hb hp (le_trans (by gcongr) hm) hn hB.test hA


theorem SampleRate.spin_bound
    (hz : SampleRate he ω Y n N T r e u Z)
    (hb : Budget N T P r u) (hp : price 24 (N+1) ≤ P)
    (hm : 32*(((Halo.grow Y (n+N)).card+2*N:ℕ):ℝ) ≤ P) (hn : 1 ≤ N)
    (h : Clears he ω (Halo.grow Y (n+1+q)) T r δ q (Z 0))
    (hg : Clears he ω (Halo.grow Y (n+1+q)) T r δ q (backwards (Z 0)))
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hT : Real.exp (-T) ≤ burst r J q)
    (hV : Circuit ω Λ (Halo.grow Y n) d V) (hA : Aligned V)
    (hs : Priced he ω Y n d 2 (1+q+q) J R (Z 0))
    (hc : ∀ t ∈ Icc 0 1, ‖Z t V‖ ≤ c) :
    u*r^2 * ‖Z 0 (bracket Hs V)‖ ≤ u * chargeError he (Halo.grow Y n) r J δ R q +
      Grid.count N * (1/2^N) + Grid.fee N * c := by
  have ha := hz P hb hp hm hn d V hV hA
  have hd := h.local_spin e hg hw hR hT hV hA hs
  have hf := (norm_le_norm_sub_add ..).trans (add_le_add ha (Grid.estimate_bound N hc))
  rw [map_smul,norm_smul,Real.norm_of_nonneg hb.slow] at hf
  rw [norm_sub_rev] at hd
  have hh := mul_le_mul_of_nonneg_left
    ((norm_le_norm_sub_add ..).trans (add_le_add_left hd _)) hb.slow
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at hh
  linarith only [hh,hf]



/-- When a right block moves to the right, the adjoint test moves in the
positive Stage direction. The spin derivative picks up a minus sign. -/
theorem SampleRate.reverse_bound
    (hz : SampleRate he ω Y n N T r e u (fun t => backwards (Z t)))
    (hb : Budget N T P r u) (hp : price 24 (N+1) ≤ P)
    (hm : 32*(((Halo.grow Y (n+N)).card+2*N:ℕ):ℝ) ≤ P) (hn : 1 ≤ N)
    (h : Clears he ω (Halo.grow Y (n+1+q)) T r δ q (Z 0))
    (hg : Clears he ω (Halo.grow Y (n+1+q)) T r δ q (backwards (Z 0)))
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hT : Real.exp (-T) ≤ burst r J q)
    (hV : Circuit ω Λ (Halo.grow Y n) d V) (hA : Aligned V)
    (hs : Priced he ω Y n d 2 (1+q+q) J R (Z 0))
    (hc : ∀ t ∈ Icc 0 1, ‖Z t V‖ ≤ c) :
    u*r^2 * ‖Z 0 (bracket Hs V)‖ ≤ u * chargeError he (Halo.grow Y n) r J δ R q +
      Grid.count N * (1/2^N) + Grid.fee N * c := by
  have hu := hz.spin_bound hb hp hm hn hg (by rwa [backwards_back])
    hw hR hT hV.adjoint hA.adjoint hs.adjoint
    (c:=c) (by simpa only [backwards_apply,Matrix.conjTranspose_conjTranspose] using hc)
  rwa [backwards_spin,norm_neg] at hu


end Charge
end Hubbard.Electron
