module

public import Hubbard.DelayPrice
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



/-- A measurement interval starts with both ends clear, then one block stays
fixed and the other moves to the right. -/
structure SampleRight (he : Even (L+3)) (ω : Ordering (Site L)) (Y : Finset (Site L))
    (n N q : ℕ) (u T r e δ : ℝ) (W : Operator (Site L) →L[ℝ] E)
    (Z : ℝ → Operator (Site L) →L[ℝ] E) : Prop where
  start : Z 0 = W
  right : Clears he ω (Halo.grow Y (n+1+q)) T r δ q W
  left : Clears he ω (Halo.grow Y (n+1+q)) T r δ q (backwards W)
  stage : SampleRate he ω Y n N T r e u (fun t => backwards (Z t))

def stepCost (he : Even (L+3)) (Y : Finset (Site L)) (n N q : ℕ) (u t r J δ R : ℝ) :=
  u * r^2 * delayCost he Y n t r J R +
  u * chargeError he (Halo.grow Y n) r J δ (2*R) q + Grid.count N * (1/2^N)

theorem TwoSlots.read
    (h : TwoSlots he ω (Halo.grow Y (n+4*q)) t T r e δ q W F)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (ht : 1 ≤ J^q * R) (hv : 0 ≤ t)
    (ha : Affordable he (Halo.grow Y (n+4*q)) t r J δ R q)
    (hs : Priced he ω Y n (d+1) 1 (3*q) J R W)
    (hA : Circuit ω Λ (Halo.grow Y n) 0 U) (hU : Aligned U)
    (hB : Circuit ω Λ (Halo.grow Y n) d V) (hV : Aligned V)
    (hZ : SampleRight he ω Y n N q u T r e δ (F t U) Z)
    (hb : Budget N T P r u) (hp : price 24 (N+1) ≤ P)
    (hm : 32*(((Halo.grow Y (n+N)).card+2*N:ℕ):ℝ) ≤ P) (hn : 1 ≤ N)
    (hT : Real.exp (-T) ≤ burst r J q) (hc : ∀ s ∈ Icc 0 1, ‖Z s V‖ ≤ c) :
    u*r^2 * ‖W (U * bracket Hs V)‖ ≤ stepCost he Y n N q u t r J δ R + Grid.fee N * c := by
  have h₁ := h.delay hw hR ht ha hs hA hU hB hV hv
  have h₂ := h.transfer hw hR ht ha hs hA (v:=t) ⟨hv,le_rfl⟩
  have h₃ := hZ.stage.reverse_bound hb hp hm hn (by rw [hZ.start];exact hZ.right)
    (by rw [hZ.start];exact hZ.left) hw (show 0 ≤ 2*R by positivity) hT hB hV
    (by rw [hZ.start];exact h₂.narrow (by omega) (by decide) le_rfl) hc
  rw [hZ.start] at h₃
  rw [norm_sub_rev] at h₁
  have h₄ := mul_le_mul_of_nonneg_left
    ((norm_le_norm_sub_add ..).trans (add_le_add_left h₁ _)) (mul_nonneg hb.slow (sq_nonneg r))
  rw [mul_add] at h₄
  exact h₄.trans ((add_le_add_right h₃ _).trans_eq (by unfold stepCost;ring))



def cleanPrice (Ω : Finset (Site L)) (r J δ R : ℝ) (q : ℕ) :=
  2 * (Ω.card:ℝ) * (δ + burst r J q * R)

def readCost (he : Even (L+3)) (Y : Finset (Site L)) (n N q : ℕ) (u t r J δ R : ℝ) :=
  (2*(u*r^2)) * cleanPrice (Halo.grow Y n) r J δ R q + stepCost he Y n N q u t r J δ R

def Reads (he : Even (L+3)) (ω : Ordering (Site L)) (Y : Finset (Site L))
    (n N q d : ℕ) (u T r e δ c : ℝ)
    (F : Operator (Site L) →L[ℝ] Operator (Site L) →L[ℝ] E) : Prop :=
  ∀ x ∈ Halo.grow Y n, ∀ y ∈ Halo.grow Y n, 0 < multiplicity (squareBox he) x y →
    ∀ B, Circuit ω (squareBox he) (Halo.grow Y n) d B → Aligned B →
    ∃ Z, SampleRight he ω Y n N q u T r e δ (F (seat ω x y)) Z ∧
      ∀ s ∈ Icc 0 1, ‖Z s B‖ ≤ c

/-- One less transport hop is sufficient in all sampled values, regardless
of the number of Majorana letters or of diagonal multipliers. -/
theorem TwoSlots.descend
    (h : TwoSlots he ω (Halo.grow Y (n+4*q)) t T r e δ q W F)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (ht : 1 ≤ J^q * R) (hv : 0 ≤ t)
    (ha : Affordable he (Halo.grow Y (n+4*q)) t r J δ R q)
    (hs : Priced he ω Y n (d+1) 1 (3*q) J R W)
    (h₀ : Clears he ω (Halo.grow Y n) T r δ q W)
    (h₁ : Clears he ω (Halo.grow Y n) T r δ q (backwards W))
    (hV : Circuit ω Λ (Halo.grow Y n) (d+1) V)
    (hb : Budget N T P r u) (hp : price 24 (N+1) ≤ P)
    (hm : 32*(((Halo.grow Y (n+N)).card+2*N:ℕ):ℝ) ≤ P) (hn : 1 ≤ N)
    (hT : Real.exp (-T) ≤ burst r J q)
    (hc : Reads he ω Y n N q d u T r e δ c (F t)) :
    2*(u*r^2) * ‖W V‖ ≤ readCost he Y n N q u t r J δ R + Grid.fee N * c := by
  have hf := h₀.both_clean h₁ hw hR (hs.narrow le_rfl le_rfl (by omega)) hV
  obtain ⟨x,hx,y,hy,hxy,B,hB,hA,heq⟩ := hV.compress
  obtain ⟨Z,hZ,hg⟩ := hc x hx y hy hxy B hB hA
  have hu := Mask.Product.seat ω hx hy
  have hh := h.read hw hR ht hv ha hs (.mask hu) hu.aligned hB hA hZ hb hp hm hn hT hg
  rw [← heq,map_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  have he' := mul_le_mul_of_nonneg_left
    ((norm_le_norm_sub_add ..).trans (add_le_add_left hf _))
    (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (mul_nonneg hb.slow (sq_nonneg r)))
  unfold readCost cleanPrice
  linarith only [he',hh]


end Charge
end Hubbard.Electron
