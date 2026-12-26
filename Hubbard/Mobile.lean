module

public import Hubbard.Series

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Signal
open Support Exchange Flip Pieces
variable {S J : Type} [CommGroup S] (F : J → Bank S) {L : ℕ} (he : Even (L+3))
    (Y : Finset (Site L)) (d m : ℕ)

open Circuit
variable [Fintype S] (t u e : ℝ)

variable (w : List (Frame (Site L) S))
namespace Bank
variable (M : Bank S)

def mix {B : Type} [NormedRing B] [NormedAlgebra ℂ B] (f : S → B) :=
  ∑ l, ((M.a l * Complex.I) • f (M.k l) + (conj (M.a l) * Complex.I) • f ((M.k l)⁻¹))

def effort (R : ℝ) := ∑ l, 2 * ‖M.a l‖ * Real.exp (exposure t u R (M.k l) w)

omit [Fintype S] in
theorem mix_eq {B : Type} [NormedRing B] [NormedAlgebra ℂ B] (f : S → B) :
    M.mix f = M.op B f 1 := by
  simp [mix,Bank.op,signal_apply]

omit [Fintype S] in
theorem mix_mul {B : Type} [NormedRing B] [NormedAlgebra ℂ B] (f : S → B) (V : B) :
    M.mix (fun s => f s * V) = M.mix f * V := by
  simp only [mix,Finset.sum_mul,add_mul,smul_mul_assoc]

theorem mix_apply {B : Type} [NormedRing B] [NormedAlgebra ℂ B] (f : S → S → B)
    (s : S) : M.mix f s = M.mix (fun x => f x s) := by
  simp only [mix,Finset.sum_apply,Pi.add_apply,Pi.smul_apply]

def bill := M.mix (fun k => ratio he Y d t u e k w)

variable {he Y d t u e w M}
theorem bill_eq {s : S} (hs : quiet Y d w s) (hk : ∀ l, inside Y w (M.k l)) :
    bill he Y d t u e w M s * run (squareBox he) t u e w s =
      M.op (Operator (Site L)) (run (squareBox he) t u e w) s := by
  rw [bill,mix_apply,← mix_mul,op,signal_apply]
  unfold mix
  exact Finset.sum_congr rfl fun i _ => by
    simp only [ratio_eq hs (hk i),ratio_eq hs (hk i).inv]

theorem bill_first (hk : ∀ l, inside Y w (M.k l)) :
    bill he Y d t u e w M 1 = M.mix (run (squareBox he) t u e w) *
      exp (length w • generator (squareBox he) t u e) := by
  have hh := bill_eq (d:=d) (he:=he) (t:=t) (u:=u) (e:=e) quiet_one hk
  rw [mix_eq,← hh,mul_assoc,run_inverse,mul_one]


variable [Fintype J] {F : J → Bank S} {R : ℝ}

theorem bill_cost (hw : spread F w) (hk : ∀ l, inside Y w (M.k l))
    (hR : R * speed t u 1 ≤ 1/2) (ht : length w ≤ R) :
    Cost (sources (X:=Site L) F) d (bill he Y d t u e w M) (effort t u w M R) := by
  unfold bill mix effort
  refine Cost.sum _ ?_
  intro i _
  have h1 := (ratio_bound (he:=he) (e:=e) (d:=d) hw (hk i) hR ht).smul (M.a i*Complex.I)
  have h2 := (ratio_bound (he:=he) (e:=e) (d:=d) hw (hk i).inv hR ht).smul
    (conj (M.a i)*Complex.I)
  apply (h1.add h2).mono
  rw [exposure_inv,norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_I]
  exact le_of_eq (by ring)

end Bank
end Signal
end Record
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Signal
open Support Exchange Flip Pieces
variable {S J : Type} [CommGroup S] (F : J → Bank S) {L : ℕ} (he : Even (L+3))
    (Y : Finset (Site L)) (d m : ℕ)

open Circuit
variable [Fintype S] (t u e : ℝ)

def Mobile (R B : ℝ) (V : Operator (Site L)) : Prop :=
  ∀ W, valid F he Y d t u e W → clock W ≤ R →
    Cost (sources (X:=Site L) F) d (push W (fixed S V)) B

variable {t u e he Y d F} {V Z : Operator (Site L)} {R B C : ℝ}

theorem Mobile.mono (h : Mobile F he Y d t u e R B V) (hc : B ≤ C) :
    Mobile F he Y d t u e R C V := fun W hw ht => (h W hw ht).mono hc

theorem Mobile.mul (h : Mobile F he Y d t u e R B V)
    (g : Mobile F he Y d t u e R C Z) (hb : 0 ≤ B) :
    Mobile F he Y d t u e R (B*C) (V*Z) := by
  intro W hw ht
  rw [show fixed S (V*Z) = fixed S V * fixed S Z from rfl,push_mul]
  exact (h W hw ht).mul (g W hw ht) hb

theorem Mobile.smul (h : Mobile F he Y d t u e R B V) (z : ℂ) :
    Mobile F he Y d t u e R (‖z‖*B) (z • V) := by
  intro W hw ht
  rw [show fixed S (z • V) = z • fixed S V from rfl,push,map_smul]
  exact (h W hw ht).smul z

theorem Mobile.add (h : Mobile F he Y d t u e R B V)
    (g : Mobile F he Y d t u e R C Z) :
    Mobile F he Y d t u e R (B+C) (V+Z) := by
  intro W hw ht
  rw [show fixed S (V+Z) = fixed S V + fixed S Z from rfl,push,map_add]
  exact (h W hw ht).add (g W hw ht)

theorem Mobile.one :
    Mobile F he Y d t u e R 1 1 := by
  intro W _ _
  rw [show fixed S (1 : Operator (Site L)) = 1 from rfl,push_eq,mul_one,process_rewind]
  exact Cost.one

theorem Mobile.start {T : Finset (Site L)}
    (h : In (spinOrder _) T (act (shiba (squareBox he) (spinOrder _)) V))
    (ht : T.card ≤ m) (hy : T ⊆ Y) (hR : R * speed t u m ≤ 1/2) :
    Mobile F he Y d t u e R (2*‖V‖) V := by
  intro W hw hz
  have ha : Layer F he Y d m 0 (fixed S V) := Layer.start h ht hy
  have h1 := (mul_le_mul_of_nonneg_right hz (speed_nonneg m t u)).trans hR
  have h2 : ‖fixed S V‖ ≤ ‖V‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg V)).mpr fun _ => le_rfl
  exact (hw.cost ha h1).mono (mul_le_mul_of_nonneg_left h2 (by norm_num))


theorem Mobile.charge {w : List (Frame (Site L) S)} (h : Mobile F he Y d t u e R B V)
    (ht : length w/2 ≤ R) : ‖chargeAt (half (squareBox he) t u e w) V‖ ≤ B := by
  have hh : valid F he Y d t u e [neutralStep he t u e w] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    refine ⟨fun _ => 1,⟨fun _ _ => norm_one,fun _ => ?_,fun _ _ _ _ _ => rfl⟩,rfl⟩
    exact ⟨∅,by simp,fun _ _ _ _ => rfl⟩
  have hc : clock [neutralStep he t u e w] ≤ R := by
    simpa [Circuit.clock,neutralStep,abs_of_nonneg (length_nonneg w)] using ht
  have hn := (h _ hh hc).bound 1
  rwa [neutral_push] at hn



end Signal
end Record
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Signal
open Support Exchange Flip Pieces
variable {S J : Type} [CommGroup S] (F : J → Bank S) {L : ℕ} (he : Even (L+3))
    (Y : Finset (Site L)) (d m : ℕ)

open Circuit
variable [Fintype S] (t u e : ℝ)

variable (w : List (Frame (Site L) S))

def gap (M : Bank S) (V : Operator (Site L)) :=
  ‖exp (-(half (squareBox he) t u e w)) * V * exp (half (squareBox he) t u e w) -
    M.mix (run (squareBox he) t u e w) * exp (length w • generator (squareBox he) t u e)‖

variable [Fintype J] {F he d t u e w}
  {Z : J → Finset (Site L)} {W : J → Operator (Site L)} {R r b c : ℝ}

theorem separated_order (hu : 0 ≤ u) (hg : (generator (squareBox he) t u e).PosSemidef)
    (hw : IsSelfAdjoint (∑ j, W j)) (hm : ∀ i j, Commute (W i) (W j))
    (hs : Home F Z w) (hd : Apart Z d)
    (hr : 0 ≤ r) (hr' : 2*r ≤ 1) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hR : R * speed t u 1 ≤ 1/2) (ht : length w + length w/2 ≤ R)
    (hv : ∀ i, Bank.normCost (F i) ≤ r)
    (hx : ∀ i, Mobile F he (Z i) d t u e R r (W i))
    (hq : ∀ i, Bank.effort t u w (F i) R ≤ b)
    (h1 : ∀ i, gap he t u e w (F i) (W i) ≤ c) :
    ∑ j, W j ≤ (Fintype.card J * price d r (r+b) c) • (1 : Operator (Site L)) +
      length w • generator (squareBox he) t u e := by
  let D (i : J) := push (series he (Z i) d t u e w) (fixed S (W i)) -
    Bank.bill he (Z i) d t u e w (F i)
  have hy := hs.spread hd.disjoint
  have ht' : length w ≤ R := (le_add_of_nonneg_right (div_nonneg (length_nonneg w) (by norm_num : (0:ℝ) ≤ 2))).trans ht
  refine order (squareBox he) t u e w (d:=d) (E:=D) hu hg hw
    (fun _ => quiet_one) hr hr' (add_nonneg hr hb) hc hm (hs.separate hd) hv
    (fun j => (hx j).charge ((le_add_of_nonneg_left (length_nonneg w)).trans ht)) ?_ ?_ ?_
  · intro j s hp
    dsimp only [D]
    rw [Pi.sub_apply,sub_mul,series_eq hp,Bank.bill_eq hp (hs j)]
  · intro j
    have ha := hx j _ (series_valid hy) (by rwa [series_time])
    have hh := (Bank.bill_cost (he:=he) (e:=e) (d:=d) hy (hs j) hR ht').mono (hq j)
    exact ha.sub hh
  intro j
  dsimp only [D]
  rw [Pi.sub_apply,series_first,Bank.bill_first (hs j)]
  exact h1 j

end Signal
end Record
end Hubbard.Electron
