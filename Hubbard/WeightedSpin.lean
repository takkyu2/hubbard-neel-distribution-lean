module

public import Hubbard.BondPrices
public import Hubbard.SampleSpin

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



theorem Aligned.adjoint (h : Aligned A) : Aligned Aᴴ := by
  intro i
  have hh := congrArg Matrix.conjTranspose (h i).eq
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,bad_adj] at hh
  exact hh.symm

theorem spin_self (he : Even (L+3)) (ω : Ordering (Site L)) :
    (spinGenerator he ω)ᴴ = spinGenerator he ω := by
  simp only [spinGenerator,Exchange.sum,unperturbed,Matrix.conjTranspose_neg,
    Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

omit [CompleteSpace E] in
theorem backwards_spin (W : Operator (Site L) →L[ℝ] E)
    (he : Even (L+3)) (ω : Ordering (Site L)) (A : Operator (Site L)) :
    backwards W (bracket (spinGenerator he ω) Aᴴ) = -W (bracket (spinGenerator he ω) A) := by
  rw [backwards_apply,bracket,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,spin_self,bracket,← neg_sub,map_neg]



theorem Stage.spin_sample
    (hz : Stage he ω Z (Halo.grow Y n).card N T r e u)
    (hb : Budget N T P r u) (hp : price 24 (N+1) ≤ P)
    (hm : 32*(((Halo.grow Y n).card+2*N:ℕ):ℝ) ≤ P) (hn : 1 ≤ N)
    (h : Clears he ω (Halo.grow Y (n+1+q)) T r δ q (Z 0))
    (hg : Clears he ω (Halo.grow Y (n+1+q)) T r δ q (backwards (Z 0)))
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hT : Real.exp (-T) ≤ burst r J q)
    (hV : Circuit ω Λ (Halo.grow Y n) d V) (hA : Aligned V)
    (hs : Priced he ω Y n d 2 (1+q+q) J R (Z 0)) :
    ‖(u*r^2) • Z 0 (bracket Hs V) - Grid.estimate N (fun z => Z z V)‖ ≤
      u * chargeError he (Halo.grow Y n) r J δ R q + Grid.count N * (1/2^N) := by
  have ha := hz.recover hb hp hm hn hV.test hA
  have hc := h.local_spin e hg hw hR hT hV hA hs
  rw [map_smul] at ha
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ ha)
  rw [norm_sub_rev,mul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg hb.slow]
  exact mul_le_mul_of_nonneg_left hc hb.slow

theorem Stage.spin_bound
    (hz : Stage he ω Z (Halo.grow Y n).card N T r e u)
    (hb : Budget N T P r u) (hp : price 24 (N+1) ≤ P)
    (hm : 32*(((Halo.grow Y n).card+2*N:ℕ):ℝ) ≤ P) (hn : 1 ≤ N)
    (h : Clears he ω (Halo.grow Y (n+1+q)) T r δ q (Z 0))
    (hg : Clears he ω (Halo.grow Y (n+1+q)) T r δ q (backwards (Z 0)))
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hT : Real.exp (-T) ≤ burst r J q)
    (hV : Circuit ω Λ (Halo.grow Y n) d V) (hA : Aligned V)
    (hs : Priced he ω Y n d 2 (1+q+q) J R (Z 0))
    (hc : ∀ t ∈ Icc 0 1, ‖Z t V‖ ≤ c) :
    u*r^2 * ‖Z 0 (bracket Hs V)‖ ≤ u * chargeError he (Halo.grow Y n) r J δ R q +
      Grid.count N * (1/2^N) + Grid.fee N * c := by
  have ha := hz.spin_sample hb hp hm hn h hg hw hR hT hV hA hs
  have hc' := (norm_le_norm_sub_add ..).trans (add_le_add ha (Grid.estimate_bound N hc))
  rwa [norm_smul,Real.norm_of_nonneg (mul_nonneg hb.slow (sq_nonneg _))] at hc'



/-- When a right block moves to the right, the adjoint test moves in the
positive Stage direction. The spin derivative picks up a minus sign. -/
theorem Stage.reverse_bound
    (hz : Stage he ω (fun t => backwards (Z t)) (Halo.grow Y n).card N T r e u)
    (hb : Budget N T P r u) (hp : price 24 (N+1) ≤ P)
    (hm : 32*(((Halo.grow Y n).card+2*N:ℕ):ℝ) ≤ P) (hn : 1 ≤ N)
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
