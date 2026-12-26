module

public import Hubbard.Sparse

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)


variable {i j : X} {R S : Operator X}

theorem gen_flip (h : i ≠ j) : Flips i (gen o i j) := by
  have ha : bad i * (make o i j)ᴴ = 0 := by
    simpa only [Matrix.conjTranspose_mul,bad_adj,Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose (empty_pair o i j)
  have hb : (make o i j)ᴴ * bad i = (make o i j)ᴴ := by
    simpa only [Matrix.conjTranspose_mul,bad_adj] using
      congrArg Matrix.conjTranspose (born_pair o h)
  rw [Flips,gen,mul_sub,sub_mul,ha,hb,born_pair o h,empty_pair,sub_zero,zero_sub,sub_eq_add_neg]

theorem transfer_flip (h : i ≠ j) : Flips i (transfer o i j) := by
  rw [Flips,flip o h,good,mul_sub,mul_one,sub_add_cancel]

theorem gen_swap (i j : X) : gen o i j = gen o j i := by rw [gen,make_swap,gen]

theorem Flips.pair (hr : Flips i R) (hs : Flips i S) : Commute (bad i) (R*S) := by
  have hr' : bad i * R = R - R * bad i := eq_sub_of_add_eq hr
  have hs' : bad i * S = S - S * bad i := eq_sub_of_add_eq hs
  rw [Commute,SemiconjBy,← mul_assoc,hr',sub_mul,mul_assoc R (bad i),hs',
    mul_sub,sub_sub_cancel,mul_assoc]

theorem Flips.even (hr : Flips i R) (hs : Flips i S) : Commute (bad i) (Fermion.bracket R S) :=
  (hr.pair hs).sub_right (hs.pair hr)

theorem Flips.right (hs : Flips i S) (hr : Commute (bad i) R) :
    Flips i (Fermion.bracket R S) := by
  have hh := hs.bracket hr
  rw [show Fermion.bracket R S = -Fermion.bracket S R by rw [Fermion.bracket,Fermion.bracket,neg_sub]]
  rw [Flips,mul_neg,neg_mul,← neg_add]
  exact congrArg Neg.neg hh

theorem Flips.estimate {ψ : Ket X} {p c : ℝ}
    (h : Flips i R) (hs : Sparse ψ p) (hn : mass ψ = 1) (hr : ‖R‖ ≤ c) :
    |(ev ψ R).re| ≤ 2*c*p := by
  have hl := Bound.left hn hr (bad_adj i) (hs i)
  have hr' := Bound.right hn hr (hs i)
  apply (Complex.abs_re_le_norm _).trans
  conv_lhs => rw [← show bad i * R + R * bad i = R from h,ev_add]
  exact (norm_add_le _ _).trans ((add_le_add hl hr').trans_eq (by ring))

structure OddBond (o : Ordering X) (B : X → X → Operator X) : Prop where
  built : ∀ x y, Built o x y (B x y)
  bound : ∀ x y, ‖B x y‖ ≤ 8
  flip : ∀ {x y}, x ≠ y → Flips x (B x y)
  symm : ∀ x y, B x y = B y x

theorem odd_gen : OddBond o (gen o) :=
  ⟨gen_built o,gen_norm o,fun h => gen_flip o h,gen_swap o⟩

theorem odd_transfer : OddBond o (transfer o) :=
  ⟨transfer_built o,fun i j => (transfer_norm o i j).trans (by norm_num),
    fun h => transfer_flip o h,transfer_swap o⟩

theorem odd_excite : OddBond o (excite o) :=
  ⟨excite_built o,excite_norm o,fun h => excite_flip o h,excite_swap o⟩



end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange

variable {L : ℕ} (he : Even (L+3)) (o : Ordering (Site L))
local notation "G" => squareBox he
local notation "Y" => Site L




def pole (e : Bond L) : Y :=
  if Torus.sign e.1 = 1 then e.1 else tip G e

theorem pole_pos (e : Bond L) : Torus.sign (pole he e) = 1 := by
  rw [pole]
  split
  · assumption
  next h =>
    change Torus.sign (e.1 + project L (step e.2)) = _
    rw [Torus.sign_step he]
    have hs := Torus.sign_sq e.1
    have hh : Torus.sign e.1 = -1 := (sq_eq_one_iff.mp (by rwa [sq])).resolve_left h
    rw [hh,neg_neg]

variable {o} {A B C : Site L → Site L → Operator (Site L)}

theorem OddBond.pole (ha : OddBond o A) (e : Bond L) :
    Flips (Exchange.pole he e) (term he A e) := by
  have h : e.1 ≠ tip G e := (squareBox he).ne _ _
  rw [Exchange.pole,term]
  split
  · exact ha.flip h
  rw [ha.symm]
  exact ha.flip h.symm

theorem OddBond.other (ha : OddBond o A) {e f : Bond L} (hne : Exchange.pole he f ≠ Exchange.pole he e) :
    Commute (bad (Exchange.pole he f)) (term he A e) := by
  have h := pole_pos he f
  apply ha.built _ _ _ (bad_comm ..) (bad_comm ..)
  apply away
  · intro heq
    rw [heq] at h
    exact hne (by rw [heq]; conv_rhs => rw [Exchange.pole,ite_eq_left h])
  intro heq
  have hm : Torus.sign e.1 ≠ 1 := by
    rw [heq] at h
    change Torus.sign (e.1 + project L (step e.2)) = 1 at h
    rw [Torus.sign_step he] at h
    linarith
  exact hne (by rw [heq]; conv_rhs => rw [Exchange.pole,ite_eq_right hm])

theorem odd_three (ha : OddBond o A) (hb : OddBond o B) (hc : OddBond o C)
    (e f g : Bond L) : ∃ i : Y,
      Flips i (bracket (bracket (term he A e) (term he B f)) (term he C g)) := by
  by_cases hef : pole he e = pole he f
  · refine ⟨pole he g,(hc.pole he g).right ?_⟩
    by_cases h : pole he g = pole he e
    · rw [h]
      exact (ha.pole he e).even (hef.symm ▸ hb.pole he f)
    have hx := ha.other he h
    have hy := hb.other he (fun e => h (e.trans hef.symm))
    exact (hx.mul_right hy).sub_right (hy.mul_right hx)
  by_cases heg : pole he e = pole he g
  · exact ⟨_,((hb.pole he f).right (ha.other he (Ne.symm hef))).bracket
      (hc.other he (fun e => hef (heg.trans e.symm)))⟩
  exact ⟨_,((ha.pole he e).bracket (hb.other he hef)).bracket (hc.other he heg)⟩



variable {ψ : Ket (Site L)} {p : ℝ}

private theorem sum_real_bound {I : Type} (s : Finset I) (F : I → Operator Y) {v b : ℝ}
    (hc : (s.card:ℝ) ≤ v) (hb : 0 ≤ b)
    (h : ∀ i, |(ev ψ (F i)).re| ≤ b) : |(ev ψ (∑ i ∈ s, F i)).re| ≤ v*b := by
  rw [ev_sum,Complex.re_sum]
  have hh := Finset.sum_le_card_nsmul s _ _ fun i _ => h i
  rw [nsmul_eq_mul] at hh
  exact (Finset.abs_sum_le_sum_abs _ _).trans (hh.trans (mul_le_mul_of_nonneg_right hc hb))

theorem card_near (e : Bond L) : ((near he e).card:ℝ) ≤ 8 := by
  exact_mod_cast near_bound he e

theorem card_two (e f : Bond L) : ((near he e ∪ near he f).card:ℝ) ≤ 16 := by
  exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add (near_bound he e) (near_bound he f))

theorem card_three (e f g : Bond L) : ((near he e ∪ near he f ∪ near he g).card:ℝ) ≤ 24 := by
  have h : ((near he e ∪ near he f ∪ near he g).card:ℝ) ≤
      ((near he e ∪ near he f).card:ℝ) + (near he g).card := by
    exact_mod_cast Finset.card_union_le _ _
  linarith only [h,card_two he e f,card_near he g]

theorem card_bond (L : ℕ) :
    ((Finset.univ : Finset (Bond L)).card : ℝ) = 2*XY.volume L := by
  simp [Bond,Edge,XY.volume,mul_comm]

theorem triple_small (ha : OddBond o A) (hb : OddBond o B) (hc : OddBond o C)
    (hs : Sparse ψ p) (hn : mass ψ = 1) (hp : 0 ≤ p) :
    |(ev ψ (bracket (bracket (sum G A) (sum G B)) (sum G C))).re| ≤
      1048576 * XY.volume L * p := by
  rw [bracket_bonds he o _ _ ha.built hb.built,sum_bracket]
  refine (sum_real_bound _ _ (card_bond L).le (show 0 ≤ 8*(16*(4096*p)) by positivity) ?_).trans_eq
    (by ring)
  intro e
  rw [sum_bracket]
  apply sum_real_bound _ _ (card_near he e) (by positivity)
  intro f
  rw [bracket_three he o _ _ _ ha.built hb.built hc.built]
  apply sum_real_bound _ _ (card_two he e f) (by positivity)
  intro g
  obtain ⟨i,hi⟩ := odd_three he ha hb hc e f g
  have h1 := Bound.comm (Bound.comm (ha.bound e.1 (tip G e)) (hb.bound f.1 (tip G f)))
    (hc.bound g.1 (tip G g))
  exact (hi.estimate hs hn h1).trans_eq (by ring)



theorem bracket_four (ha : OddBond o A) (hb : OddBond o B) (hc : OddBond o C)
    (e f g : Bond L) :
    bracket (bracket (bracket (term he A e) (term he B f)) (term he C g)) (sum G (gen o)) =
      ∑ k ∈ near he e ∪ near he f ∪ near he g,
        bracket (bracket (bracket (term he A e) (term he B f)) (term he C g)) (term he (gen o) k) := by
  rw [sum,bracket_sum]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  simp only [Finset.mem_union,not_or] at hk
  have p := far he hk.1.1 (ha.built _ _) (gen_built o _ _)
  have q := far he hk.1.2 (hb.built _ _) (gen_built o _ _)
  have r := far he hk.2 (hc.built _ _) (gen_built o _ _)
  have h := (p.mul_left q).sub_left (q.mul_left p)
  exact sub_eq_zero.mpr ((h.mul_left r).sub_left (r.mul_left h)).eq

def quartic (L : ℕ) : ℝ := 201326592 * XY.volume L

theorem quartic_nn : 0 ≤ quartic L := mul_nonneg (by norm_num) (volume_pos _).le

theorem quad_bound (ha : OddBond o A) (hb : OddBond o B) (hc : OddBond o C) :
    ‖bracket (bracket (bracket (sum G A) (sum G B)) (sum G C)) (sum G (gen o))‖ ≤
      quartic L := by
  rw [bracket_bonds he o _ _ ha.built hb.built,sum_bracket,sum_bracket]
  refine (Bound.sum _ _ (r:=100663296) ?_).trans_eq ?_
  · intro e _
    rw [sum_bracket,sum_bracket]
    refine (Bound.sum _ _ (r:=12582912) ?_).trans (by linarith only [card_near he e])
    intro f _
    rw [bracket_three he o _ _ _ ha.built hb.built hc.built,sum_bracket]
    refine (Bound.sum _ _ (r:=786432) ?_).trans (by linarith only [card_two he e f])
    intro g _
    rw [bracket_four he ha hb hc]
    refine (Bound.sum _ _ (r:=32768) ?_).trans (by linarith only [card_three he e f g])
    intro k _
    exact (Bound.comm (Bound.comm (Bound.comm (ha.bound _ _) (hb.bound _ _)) (hc.bound _ _))
      (gen_norm o _ _)).trans_eq (by norm_num)
  rw [card_bond,quartic]
  ring



theorem rest_built (v : Ordering X) (i j : X) : Built v i j (rest v i j) :=
  fun M a b c => c.sub_right (excite_built v _ _ M a b c)

theorem rest_small (hs : Sparse ψ p) (hn : mass ψ = 1) (hp : 0 ≤ p) :
    |(ev ψ (bracket (hopping G o - sum G (excite o)) (sum G (gen o)))).re| ≤
      6144 * XY.volume L * p := by
  rw [← sum_rest,bracket_bonds he o _ _ (rest_built _) (gen_built _)]
  refine (sum_real_bound _ _ (card_bond L).le (show 0 ≤ 8*(384*p) by positivity) ?_).trans_eq
    (by ring)
  intro e
  apply sum_real_bound _ _ (card_near he e) (by positivity)
  intro f
  let P := 1-active e.1 (tip G e)
  let W := term he (rest o) e
  let J := term he (gen o) f
  have hP : P*P=P := by simp [P,mul_sub,sub_mul,active_sq]
  have hW : W = P * term he (transfer o) e * P := rest_eq o ((squareBox he).ne _ _)
  have hl : P * W = W := by rw [hW,← mul_assoc,← mul_assoc,hP]
  have hr : W * P = W := by rw [hW,mul_assoc _ P P,hP]
  have hb : ‖W‖ ≤ 12 :=
    (Bound.sub (transfer_norm o _ _) (excite_norm o _ _)).trans_eq (by norm_num)
  have hj : ‖J‖ ≤ 8 := gen_norm o _ _
  have hu := Bound.left hn (Bound.mul hb hj) (P:=P)
    (by simp [P,active_adj]) (hs.miss _ _)
  have hv := Bound.right hn (Bound.mul hj hb) (P:=P) (hs.miss _ _)
  rw [← mul_assoc,hl] at hu
  rw [mul_assoc,hr] at hv
  apply (Complex.abs_re_le_norm _).trans
  rw [bracket,ev_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hu hv).trans_eq (by ring))



end Exchange
end Hubbard.Electron
