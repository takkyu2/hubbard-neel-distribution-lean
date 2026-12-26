module

public import Hubbard.Variational
public import Hubbard.MixedBonds

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

variable {L : ℕ} (he : Even (L+3))

private theorem two_ne : (1:ZMod (L+3)) + 1 ≠ 0 := by
  intro h
  have he : ((2:ℕ) : ZMod (L+3)) = 0 := by simpa [one_add_one_eq_two] using h
  have hd := (ZMod.natCast_eq_zero_iff ..).mp he
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

private theorem forward {x y : Site L} {a b : Bool}
    (h : y = x + project L (step a)) : x ≠ y + project L (step b) := by
  subst y
  intro he
  rw [add_assoc] at he
  have hp : project L (step a) + project L (step b) = 0 :=
    add_left_cancel (he.symm.trans (add_zero _).symm)
  have : Fact (1 < L+3) := ⟨by omega⟩
  have h1 := two_ne (L:=L)
  cases a <;> cases b <;> simp [project,step,Prod.ext_iff,h1] at hp

theorem unmatched {e f : Bond L} (h : e ≠ f) :
    (e.1 ≠ f.1 ∧ e.1 ≠ tip (squareBox he) f) ∨
    (tip (squareBox he) e ≠ f.1 ∧ tip (squareBox he) e ≠ tip (squareBox he) f) := by
  have : Fact (1 < L+3) := ⟨by omega⟩
  have hd : e.1 ≠ tip (squareBox he) e := (squareBox he).ne _ _
  by_cases h0 : e.1 = f.1
  · refine Or.inr ⟨by rw [← h0]; exact hd.symm,?_⟩
    intro hx
    apply h
    apply Prod.ext h0
    change e.1 + project L (step e.2) = f.1 + project L (step f.2) at hx
    rw [h0] at hx
    have hp := add_left_cancel hx
    cases a : e.2 <;> cases b : f.2 <;> simp [a,b,project,step] at *
  by_cases h1 : e.1 = tip (squareBox he) f
  · exact Or.inr ⟨(forward (b:=e.2) (a:=f.2) h1).symm,by rw [← h1]; exact hd.symm⟩
  exact Or.inl ⟨h0,h1⟩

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


variable {ψ : Ket (Site L)} {p : ℝ}
local notation "B" => term he (excite o)
local notation "J" => term he (gen o)
local notation "E" => term he (effective o G)


theorem Sparse.row (hs : Sparse ψ p) (hn : mass ψ = 1) (hp : 0 ≤ p) (e : Bond L) :
    |(∑ f ∈ near he e, (ev ψ (bracket (B e) (J f))).re) -
      4 * (ev ψ (E e)).re| ≤ 2048*p := by
  have hrow (f : Bond L) :
      |(ev ψ (bracket (B e) (J f))).re -
        (if e=f then 4 * (ev ψ (E e)).re else 0)| ≤ 256*p := by
    by_cases h : e = f
    · subst f
      rw [ite_eq_left rfl]
      exact (hs.diagonal o G hn ((squareBox he).ne _ _)).trans (by linarith)
    rw [ite_eq_right h,sub_zero]
    exact hs.off o hn ((squareBox he).ne _ _) (unmatched he h)
  have hc : ((near he e).card:ℝ) ≤ 8 := by exact_mod_cast near_bound he e
  have h := Finset.sum_le_card_nsmul (near he e) _ _ (fun f _ => hrow f)
  rw [nsmul_eq_mul] at h
  have hb := (Finset.abs_sum_le_sum_abs _ _).trans h
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq,ite_eq_left (near_self he e)] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring))

theorem Sparse.gain (hs : Sparse ψ p) (hn : mass ψ = 1) (hp : 0 ≤ p) :
    |Exchange.gain G o ψ - 2 * (ev ψ (sum G (effective o G))).re| ≤
      2048 * (Fintype.card (Site L):ℝ) * p := by
  have h := Finset.sum_le_card_nsmul Finset.univ _ _ (fun e _ => hs.row he o hn hp e)
  have hb := (Finset.abs_sum_le_sum_abs _ _).trans h
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,nsmul_eq_mul,Finset.card_univ,
    Fintype.card_prod,Fintype.card_bool] at hb
  push_cast at hb
  rw [Exchange.gain,bracket_bonds he o _ _ (excite_built _) (gen_built _)]
  simp only [sum,ev_sum,Complex.re_sum,term] at hb ⊢
  rw [abs_le] at hb ⊢
  constructor <;> linarith only [hb]

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

theorem Moved.bad {o p : Ordering X} {f : X ≃ X} {U : Operator X} (h : Moved o p f U) (i : X) :
    act U (Electron.bad (f i)) = Electron.bad i := by
  rw [bad_eq o,bad_eq p i,act_add,act_sub,h.gate.one,act_add,h.num,h.num,act_smul,
    h.gate.act_mul,h.num,h.num]

end Hubbard.Electron

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

namespace Sample
open XY.Square
variable (s : Sample)


open Exchange

theorem same_loss (i j : s.sites) : ev s.v (bad i) = ev s.v (bad j) := by
  obtain ⟨U,hU⟩ := moved s.o s.o (Equiv.addLeft (i-j))
  have he := hU.expect (square_sym s.even (i-j)) s.gs (volume_even s.even)
    (square_connected s.even) s.ht s.hu (squareMatching s.even) s.gs
    (bad (Equiv.addLeft (i-j) j))
  rw [hU.bad] at he
  simpa using he

theorem local_loss (i : s.sites) : (ev s.v (bad i)).re = s.loss := by
  have he := congrArg Complex.re (Half.defect_total s.o s.gs.2.1 s.gs.1)
  simp only [Complex.re_sum,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at he
  rw [s.loss_eq,← he]
  have eq : ∀ j : s.sites, (ev s.v (bad j)).re = (ev s.v (bad i)).re :=
    fun j => congrArg Complex.re (s.same_loss j i)
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem sparse : Sparse s.v (Real.sqrt s.loss) := by
  intro i
  rw [← Real.sqrt_sq (norm_nonneg _), Bound.vec_mass,mass_proj s.v (bad_adj _) (bad_sq _),
    s.local_loss]

theorem gain_estimate :
    |gain s.G s.o s.v - 2 * (ev s.v (Exchange.sum s.G (effective s.o s.G))).re| ≤
      2048 * XY.volume s.L * Real.sqrt s.loss :=
  s.sparse.gain s.even s.o s.gs.1 (Real.sqrt_nonneg _)

end Sample
end Hubbard
