module

public import Hubbard.GapMotion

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

open scoped ComplexOrder
variable {s₀ t₀ : ℝ}
  {Ψ : Operator (Site L) →L[ℝ] E}

variable {ξ : ℝ} {D : Operator (Site L)}



theorem nuclear (h : Support.In o S A) :
    bracket (atomic X) A = (1/2:ℝ) • ∑ i ∈ S, bracket (bad i) A := by
  rw [atomic,Current.left_smul,count,sum_bracket,
    show (1/2:ℂ) = (((1/2:ℝ)):ℂ) by push_cast;rfl,Complex.coe_smul]
  congr 1
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
    sub_eq_zero.mpr (away_local h hi)).symm

theorem impulse_decomp (he : Even (L+3)) (r e : ℝ) (h : Support.In ω Ω V) :
    bracket (K he ω r e) V = bracket (atomic (Site L)) V + impulse he ω Ω r V := by
  have hx : Commute ((e:ℂ) • (1:Operator (Site L))) V := (Commute.one_left _).smul_left _
  rw [K,centered_eq,Current.left_sub,Current.left_sub,
    show bracket ((e:ℂ) • (1:Operator (Site L))) V = 0 from sub_eq_zero.mpr hx,sub_zero,
    Current.left_smul,Complex.coe_smul,← sum_transfer ω (squareBox he),Exchange.sum,sum_bracket,
    impulse,neg_smul,← sub_eq_add_neg]
  congr 2
  exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha =>
    sub_eq_zero.mpr (near_support he h a ha)).symm

theorem Spend.nuclear (h : Spend o G S d A 1) :
    Spend o G S d (bracket (atomic X) A) (S.card:ℝ) := by
  rw [Charge.nuclear h.local_support]
  have hh : Spend o G S d (∑ i ∈ S, bracket (bad i) A) ((S.card:ℝ) * 2) := by
    refine Spend.sum _ fun i hi => ?_
    have ht := (Circuit.mask (Mask.Product.defect hi)).spend.comm h
    simpa only [Nat.zero_add,mul_one] using ht
  refine (hh.scale _).bound ?_
  rw [abs_of_pos (by norm_num)]
  exact le_of_eq (by ring)



theorem Spend.impulse (h : Spend ω Λ (Halo.grow Y n) d V 1) (r : ℝ) :
    Spend ω Λ (Halo.grow Y (n+1)) (d+1) (Charge.impulse he ω (Halo.grow Y n) r V)
      (|r| * (((touch he (Halo.grow Y n)).card:ℝ) * 8)) := by
  have hh : Spend ω Λ (Halo.grow Y (n+1)) (d+1)
      (∑ a ∈ touch he (Halo.grow Y n), bracket (Exchange.transfer ω a.1 (tip Λ a)) V)
      (((touch he (Halo.grow Y n)).card:ℝ) * 8) := by
    refine Spend.sum _ fun a ha => ?_
    obtain ⟨hx,hy⟩ := endpoints (Finset.Subset.refl _) ha
    have hg := (step_price hx hy (multiplicity_pos Λ a.1 a.2)).comm
      (h.mono (Halo.grow_mono Y (Nat.le_succ n)))
    rw [Nat.add_comm 1] at hg
    exact hg.bound (by norm_num)
  simpa only [Charge.impulse,abs_neg] using hh.scale (-r)

def kick (K D B : Operator X) := bracket K B - B * D

def kickCost (Ω : Finset (Site L)) (r : ℝ) := (Ω.card:ℝ) * (1+32*|r|) + 2

theorem Spend.kick (h : Spend ω Λ (Halo.grow Y n) d V 1)
    (hD : Spend ω Λ (Halo.grow Y n) 0 D 2) (r e : ℝ) :
    Spend ω Λ (Halo.grow Y (n+1)) (d+1) (Charge.kick (K he ω r e) D V)
      (kickCost (Halo.grow Y n) r) := by
  have hi := Halo.grow_mono Y (Nat.le_succ n)
  rw [Charge.kick,impulse_decomp he r e h.local_support]
  refine ((((h.nuclear.mono hi).lift (Nat.le_succ d)).add (h.impulse r)).sub
    (((h.mul hD).mono hi).lift (Nat.le_succ d))).bound ?_
  have ht : ((touch he (Halo.grow Y n)).card:ℝ) ≤ ((Halo.grow Y n).card:ℝ)*4 :=
    by exact_mod_cast touch_le he (Halo.grow Y n)
  unfold kickCost
  linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg r)]



theorem short_kick {M : ℕ} (hξ : 0 ≤ ξ) (hn : n ≤ M)
    (hb : 2*ξ * kickCost (Halo.grow Y M) r ≤ 1)
    (hD : Spend ω Λ (Halo.grow Y n) 0 D 2)
    (hV : Spend ω Λ (Halo.grow Y n) d V 1) (e : ℝ) :
    Spend ω Λ (Halo.grow Y (n+1)) (d+1) ((2*ξ) • kick (K he ω r e) D V) 1 := by
  refine ((hV.kick hD r e).scale _).bound (le_trans ?_ hb)
  have hS := Finset.card_le_card (Halo.grow_mono Y hn)
  rw [abs_of_nonneg (by positivity)]
  unfold kickCost
  gcongr


end Charge
end Hubbard.Electron
