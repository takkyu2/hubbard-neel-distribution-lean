module

public import Hubbard.AuxEdge

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Charge Electron.Exchange Transverse
namespace LocalTurn
variable {L : ℕ} (he : Even (L+3))
local notation "Γ" => squareBox he
local notation "Y" => Site L
local notation "ω" => spinOrder Y
variable {ψ : Ket (Site L)} {p r : ℝ} {C S : Finset (Bond L)}

local notation "T₀" => transfer ω
local notation "A₀" => gen ω
local notation "C₀" => excite ω
local notation "E₀" => effective ω Γ
variable {A : Site L → Site L → Operator (Site L)}

variable {v a : Site L → ℝ} {m d : ℝ}

open Electron.Record
local notation "P₊" => liftPlus Γ ω
local notation "Q₊" => fun i : Y => n ω i true
variable {i j k : Site L}
local notation "η" => Electron.Lattice.sign Γ

variable {I : Finset (Site L)}

theorem held_aux (i : Y) (hh : Held he ψ i d) (hs : Sparse ψ p) :
    ‖Bound.vector ((1-auxX he i) *ᵥ ψ)‖ ≤ d+p := by
  have hx : 1-auxX he i = (1-Xsite Γ i) - auxX he i * bad i := by
    rw [← auxX_good,good,mul_sub,mul_one,sub_sub_eq_add_sub]
    abel
  rw [hx,Matrix.sub_mulVec,← Matrix.mulVec_mulVec]
  refine (norm_sub_le (Bound.vector ((1-Xsite Γ i) *ᵥ ψ))
    (Bound.vector (auxX he i *ᵥ (bad i *ᵥ ψ)))).trans ?_
  exact add_le_add hh ((Bound.vec_mul _ _).trans (by rw [norm_aux,one_mul];exact hs i))

theorem z_cost (i : Y) (hn : mass ψ = 1) (hs : Sparse ψ p) :
    |(ev ψ (Zsite i)).re - (ev ψ (auxZ L i)).re| ≤ 3*p := by
  have hb : ‖auxZ L i‖ ≤ 3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_one,Complex.norm_ofNat]
    linarith only [norm_n ω i true]
  have ht := (Complex.abs_re_le_norm _).trans (Bound.right hn hb (hs i))
  rw [← auxZ_good,good,mul_sub,mul_one,ev_sub,Complex.sub_re,sub_right_comm,sub_self,
    zero_sub,abs_neg]
  exact ht

theorem wall_cost (hi : i ≠ j) (hε : η j = -η i) (hn : mass ψ = 1)
    (hh : Held he ψ j d) (hs : Sparse ψ p) :
    |2*(ev ψ (E₀ i j)).re - (1 + (ev ψ (auxX he i)).re)| ≤ 13*(d+p) := by
  have hw := held_aux he j hh hs
  have ha : (1-auxX he j)ᴴ = 1-auxX he j := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,auxX_adj]
  have hl := (Complex.abs_re_le_norm _).trans (Bound.left hn (norm_effective ω Γ i j) ha hw)
  have hr := (Complex.abs_re_le_norm _).trans (Bound.right hn (norm_effective ω Γ i j) hw)
  have hu := (Complex.abs_re_le_norm _).trans
    (Bound.left hn (show ‖(1:Operator Y)‖ ≤ 1 from norm_one.le) ha hw)
  have heq := congrArg (fun B => (ev ψ B).re) (boundary_anti he hi hε)
  rw [sub_mul,one_mul,ev_sub,Complex.sub_re,abs_le] at hl
  rw [mul_sub,mul_one,ev_sub,Complex.sub_re,abs_le] at hr
  rw [mul_one,ev_sub,ev_one,hn,Complex.sub_re,Complex.ofReal_re,abs_le] at hu
  simp only [ev_add,Complex.add_re] at heq
  rw [abs_le]
  constructor <;> linarith only [hl,hr,hu,heq]

theorem exchange_swap (i j : Y) : E₀ i j = E₀ j i := by
  rw [effective,effective,Exchange.diagonal,Exchange.diagonal,add_comm (n ω i true),
    sub_right_comm _ (n ω i true * n ω j true) _,add_comm (flipHop ω Γ i j)]

def contact (S : Finset (Bond L)) (I : Finset Y) := S ∩ Support.touch he I

theorem contact_le (S : Finset (Bond L)) (I : Finset Y) :
    (contact he S I).card ≤ I.card * 4 :=
  (Finset.card_le_card Finset.inter_subset_right).trans (Support.touch_le he I)

theorem touches {e : Bond L} (h : e ∈ contact he S I) : e.1 ∈ I ∨ tip Γ e ∈ I :=
  (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2

theorem untouched {e : Bond L} (h : e ∈ S \ contact he S I) : e.1 ∉ I ∧ tip Γ e ∉ I := by
  simp only [contact,Support.touch,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_filter,
    Finset.mem_univ,true_and] at h
  exact not_or.mp (fun hv => h.2 ⟨h.1,hv⟩)

def Rim (C : Finset (Bond L)) (I : Finset Y) (P : Y → Prop) :=
  ∀ e ∈ C, (e.1 ∉ I → P e.1) ∧ (tip Γ e ∉ I → P (tip Γ e))

theorem Rim.imp {P Q : Y → Prop} (h : Rim he C I P) (f : ∀ i, P i → Q i) :
    Rim he C I Q :=
  fun e g => ⟨fun a => f _ ((h e g).1 a),fun b => f _ ((h e g).2 b)⟩

def cap (I : Finset Y) (e : Bond L) :=
  if e.1 ∈ I then
    if tip Γ e ∈ I then (2:ℂ) • term he E₀ e else 1 + auxX he e.1
  else 1 + auxX he (tip Γ e)

theorem cap_error (e : Bond L) (h : e ∈ contact he S I) (hn : mass ψ = 1)
    (hh : Rim he (contact he S I) I (fun i => Held he ψ i d)) (hd : 0 ≤ d)
    (hs : Sparse ψ p) (hp : 0 ≤ p) :
    |2*(ev ψ (term he E₀ e)).re - (ev ψ (cap he I e)).re| ≤ 13*(d+p) := by
  have hi : e.1 ≠ tip Γ e := (squareBox he).ne _ _
  have hε : η (tip Γ e) = -η e.1 := (squareBox he).opposite _ _
  unfold cap
  split
  · split
    · rw [ev_smul,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul,
        sub_self,abs_zero]
      positivity
    next hg =>
      rw [ev_add,ev_one,hn,Complex.add_re,Complex.ofReal_re]
      exact wall_cost he hi hε hn ((hh e h).2 hg) hs
  next hg =>
    rw [ev_add,ev_one,hn,Complex.add_re,Complex.ofReal_re,term,exchange_swap]
    exact wall_cost he hi.symm (by rw [hε,neg_neg]) hn ((hh e h).1 hg) hs

theorem caps_error (hn : mass ψ = 1)
    (hh : Rim he (contact he S I) I (fun i => Held he ψ i d)) (hd : 0 ≤ d)
    (hs : Sparse ψ p) (hp : 0 ≤ p) :
    |2*(ev ψ (part he (contact he S I) E₀)).re -
      (ev ψ (∑ e ∈ contact he S I, cap he I e)).re| ≤
        (contact he S I).card * (13*(d+p)) := by
  rw [part,ev_sum,ev_sum,Complex.re_sum,Complex.re_sum,Finset.mul_sum]
  exact price_sum _ (fun e h => cap_error he e h hn hh hd hs hp)

end LocalTurn
end Hubbard
