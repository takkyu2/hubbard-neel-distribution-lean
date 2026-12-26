module

public import Hubbard.TwoSlots
public import Hubbard.LocalPulse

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



/-- A local test obtained by expanding in circuits with sum of absolute
coefficients at most one. It is homogeneous at every site. -/
structure Patch (o : Ordering X) (G : Lattice X) (S : Finset X) (A : Operator X) : Prop where
  parity : Homogeneous A
  price : ∃ k, Spend o G S k A 1

theorem Circuit.patch (h : Circuit o G S d A) : Patch o G S A :=
  ⟨h.boundary.1,d,h.spend⟩

theorem Patch.test (h : Patch o G S A) : Test o S.card A := by
  obtain ⟨_,hh⟩ := h.price
  exact ⟨h.parity,hh.norm,S,le_rfl,hh.local_support⟩

theorem Patch.adjoint (h : Patch o G S A) : Patch o G S Aᴴ := by
  obtain ⟨k,hk⟩ := h.price
  exact ⟨h.parity.adjoint,k,hk.adjoint⟩

theorem Patch.mono (h : Patch o G S A) {U : Finset X} (hu : S ⊆ U) :
    Patch o G U A := by
  obtain ⟨k,hk⟩ := h.price
  exact ⟨h.parity,k,hk.mono hu⟩

theorem Patch.support (h : Patch o G S A) : Support.In o S A := by
  obtain ⟨_,hp⟩ := h.price
  exact hp.local_support

theorem Patch.fast (h : Patch o G S A) (ha : ¬ Aligned A) :
    ∃ p ∈ S, Flips p A := by
  obtain ⟨p,hp⟩ := not_forall.mp ha
  exact ⟨p,byContradiction fun hn => hp (away_local h.support hn),(h.parity p).resolve_left hp⟩



theorem Patch.right (h : Patch ω Λ (Halo.grow Y n) V)
    (hp : p ∈ Halo.grow Y n) (w : Path L) :
    Patch ω Λ (Halo.grow Y (n+w.length)) (((24:ℝ)^w.length)⁻¹ • rightWord ω Λ V p w) := by
  obtain ⟨k,hk⟩ := h.price
  have hm := Halo.grow_mono Y (Nat.le_add_right n w.length)
  have hh := ((hk.mono hm).mul (Circuit.lowering (hm hp)).adjoint.spend).mul
    (nested_grow he ω hp w)
  refine ⟨((h.test.rightWord_ok ⟨_,le_rfl,hp,h.support⟩ Λ w).parity),_,
    (hh.scale _).bound ?_⟩
  rw [abs_of_pos (by positivity),one_mul,one_mul,inv_mul_cancel₀ (by positivity)]

theorem Patch.left (h : Patch ω Λ (Halo.grow Y n) V)
    (hp : p ∈ Halo.grow Y n) (w : Path L) :
    Patch ω Λ (Halo.grow Y (n+w.length)) (((24:ℝ)^w.length)⁻¹ • leftWord ω Λ V p w) := by
  simpa only [rightWord,leftWord,Matrix.conjTranspose_smul,star_trivial,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,mul_assoc] using
      (h.adjoint.right hp w).adjoint



def Marked (o : Ordering X) (G : Lattice X) (S : Finset X) (A : Operator X) :=
  Patch o G S A ∧ ∃ p ∈ S, Flips p A

theorem Patch.pulse (h : Patch ω Λ (Halo.grow Y n) V) (hA : Aligned V)
    (ha : a ∈ touch he (Halo.grow Y n)) :
    Marked ω Λ (Halo.grow Y (n+1)) (Charge.pulse he ω V a) := by
  obtain ⟨k,hk⟩ := h.price
  obtain ⟨hx,hy⟩ := endpoints (Finset.Subset.refl _) ha
  have ht := (step_price (o:=ω) hx hy (multiplicity_pos Λ a.1 a.2)).comm
    (hk.mono (Halo.grow_mono Y (Nat.le_succ _)))
  refine ⟨⟨(h.test.pulse hA he a).1.parity,_,(ht.scale (1/8)).bound (by norm_num)⟩,a.1,hx,?_⟩
  have hn : a.1 ≠ tip Λ a := (squareBox he).ne _ _
  rw [Charge.pulse,Flips,mul_smul_comm,smul_mul_assoc,← smul_add,
    (transfer_flip ω hn).bracket (hA _)]


theorem Patch.expand (h : Patch ω Λ (Halo.grow Y n) V) (ha : Aligned V)
    (r e u P : ℝ) (hu : 0 ≤ u) (hp : 32*((Halo.grow Y n).card:ℝ) ≤ P) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (v : J → Operator (Site L)),
      (∀ j, Marked ω Λ (Halo.grow Y (n+1)) (v j)) ∧ (∑ j, |c j|) ≤ u*(|r| * P) ∧
      u • bracket (K he ω r e) V = ∑ j, c j • v j := by
  let S := Halo.grow Y n
  have hs := h.support
  let D := touch he S
  let J := ↥D
  refine ⟨J,inferInstance,(fun _ => u * (-r) * 8),(fun d => Charge.pulse he ω V d),
    fun d => h.pulse ha d.property,?_,?_⟩
  · have hc : (Fintype.card J:ℝ) ≤ (S.card:ℝ)*4 := by
      change (Fintype.card ↥D:ℝ) ≤ _
      rw [Fintype.card_coe]
      exact_mod_cast (show D.card ≤ S.card*4 from touch_le he S)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,abs_mul,abs_mul,abs_neg,
      abs_of_nonneg hu,abs_of_pos (by norm_num : (0:ℝ)<8)]
    calc
      _ = u*(|r| * (8*(Fintype.card J:ℝ))) := by ring
      _ ≤ u*(|r| * P) := by gcongr;unfold S at hc;linarith
  rw [aligned_generator hs ha he,smul_smul]
  rw [← Finset.smul_sum,Finset.sum_coe_sort]
  simp only [Charge.pulse,← Finset.smul_sum,smul_smul]
  congr 1
  ring





end Charge
end Hubbard.Electron
