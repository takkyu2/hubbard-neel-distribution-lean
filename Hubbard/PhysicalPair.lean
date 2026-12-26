module

public import Hubbard.PatchBackground
public import Hubbard.Ordered

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY hiding term energy tip contact
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Exchange Transverse LocalTurn
namespace Seed
variable {L : ℕ} {r p m : ℝ} {he : Even (L+3)}
local notation "Y" => Site L
local notation "Γ" => squareBox he
local notation "ω" => spinOrder Y
variable {A B : Operator (Site L)} {ψ : Ket (Site L)} {S : Finset (Bond L)}
variable {I J : Finset (Site L)} {C : Finset (Bond L)}
  {d δ a : ℝ} {N : ℕ} {he' : Even (N+3)} {F : Finset Cell}
  {V : Operator (Site L)} {f : Site N ↪ Site L}
variable {x : Site L} {hN : N+3 ≤ L+3}
variable {i j : Site L}

def bare (i j : Y) :=
  (1/4:ℂ) • (Zsite i * Zsite j + (2:ℂ) • (plus ω i * minus ω j + plus ω j * minus ω i))

def physical (i j : Y) := if i = j then (9/4:ℂ) • (1 : Operator Y) else bare i j

def auxiliary (he : Even (L+3)) (i j : Y) :=
  (1/4:ℂ) • (1 - (2:ℂ) • effective ω (squareBox he) i j)

theorem zcomm (i j : Y) : Commute (Zsite i) (Zsite j) := by
  have h (s t : Bool) : Commute (n ω i s) (n ω j t) := n_commute ω i j s t
  exact ((h true true).sub_right (h true false)).sub_left
    ((h false true).sub_right (h false false))

theorem bare_adj (i j : Y) : (bare i j)ᴴ = bare i j := by
  simp only [bare,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul,Zadj,(zcomm j i).eq,adj_plus,adj_minus,
    Complex.star_def,map_div₀,map_one,map_ofNat,add_comm (plus ω j * minus ω i)]

theorem physical_adj (i j : Y) : (physical i j)ᴴ = physical i j := by
  unfold physical
  split
  · simp [Matrix.conjTranspose_smul]
  exact bare_adj i j

theorem bare_norm (i j : Y) : ‖bare i j‖ ≤ 3 := by
  have ht (k l : Y) := Bound.mul (show ‖plus ω k‖ ≤ 1 from Bound.bil ..)
    (show ‖minus ω l‖ ≤ 1 from Bound.bil ..)
  have hz (k : Y) := norm_good k (Zadj k) (Zsq k)
  have hv := Bound.add (Bound.mul (hz i) (hz j))
    (Mixed.scale_bound (by norm_num : ‖(2:ℂ)‖ = 2) (Bound.add (ht i j) (ht j i)))
  exact (Mixed.scale_bound (by norm_num : ‖(1/4:ℂ)‖ = 1/4) hv).trans (by norm_num)

theorem physical_norm (i j : Y) : ‖physical i j‖ ≤ 3 := by
  unfold physical
  split
  · rw [norm_smul,norm_one]
    norm_num
  exact bare_norm i j

theorem auxiliary_norm (he : Even (L+3)) (i j : Y) : ‖auxiliary he i j‖ ≤ 4 := by
  have hv := Bound.sub (show ‖(1:Operator Y)‖ ≤ 1 from norm_one.le)
    (Mixed.scale_bound (by norm_num : ‖(2:ℂ)‖ = 2) (norm_effective ω (squareBox he) i j))
  exact (Mixed.scale_bound (by norm_num : ‖(1/4:ℂ)‖ = 1/4) hv).trans (by norm_num)

theorem diag_aux (he : Even (L+3)) (i : Y) : ‖auxiliary he i i‖ ≤ 9/4 := by
  have hh : auxiliary he i i = (1/4:ℂ) • 1 + n ω i true * n ω i true := by
    rw [auxiliary,effective,Exchange.diagonal,flipHop,lift_occ]
    module
  rw [hh]
  apply (Bound.add _ (Bound.mul (norm_n ω i true) (norm_n ω i true))).trans
    (show 1/4 + 1*1 ≤ (9:ℝ)/4 by norm_num)
  norm_num [norm_smul]

theorem z_pair (i j : Y) :
    Zsite i * Zsite j = (1 - (2:ℂ) • Exchange.diagonal ω i j) * active i j := by
  have hc : Commute (good i) (auxZ L j) :=
    (((Commute.one_left _).sub_left (bad_n ω i j true)).smul_right (2:ℂ)).sub_right
      (Commute.one_right _)
  have hz : auxZ L i * auxZ L j = 1 - (2:ℂ) • Exchange.diagonal ω i j := by
    rw [auxZ,auxZ,Exchange.diagonal,n_commute ω j i true true,sub_mul,mul_sub,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_one,one_mul]
    module
  rw [← auxZ_good,← auxZ_good,← hz,active,← mul_assoc _ (auxZ L j),mul_assoc (auxZ L i)
    (good i),hc.eq]
  simp only [mul_assoc]

theorem auxiliary_active (he : Even (L+3)) (hi : i ≠ j) :
    auxiliary he i j * active i j = bare i j := by
  have hh : ∀ k l : Y, k ≠ l → plus ω k * minus ω l * active k l = plus ω k * minus ω l := by
    intro k l hk
    have hm : Commute (good k) (minus ω l) :=
      (Commute.one_left _).sub_left (bad_bil_away ω hk hk _ _)
    rw [active,← mul_assoc,mul_assoc (plus ω k),← hm.eq,← mul_assoc]
    have hi : plus ω k * good k = plus ω k := (Charge.turn_on ω k true).2
    have hj : minus ω l * good l = minus ω l := (Charge.turn_on ω l false).2
    rw [hi,mul_assoc,hj]
  rw [auxiliary,bare,z_pair,effective,Matrix.smul_mul,sub_mul,Matrix.smul_mul,
    sub_mul,add_mul,flip_active ω _ hi,hh _ _ hi,active_swap i j,flip_active ω _ hi.symm,
    hh _ _ hi.symm,sub_mul,Matrix.smul_mul]
  module

theorem pair_compare (he : Even (L+3)) (hn : mass ψ = 1) (hs : Sparse ψ p)
    (hp : 0 ≤ p) {w : ℝ} (hw : |w| = 1) (hi : i = j → w = 1) :
    w * (ev ψ (auxiliary he i j)).re ≤ w * (ev ψ (physical i j)).re + 8*p := by
  by_cases hij : i = j
  · rw [hi hij,hij,physical,ite_eq_left rfl,ev_smul,ev_one,hn]
    have hx := (Complex.re_le_norm _).trans ((Bound.unit hn _).trans (diag_aux he j))
    norm_num
    linarith only [hx,hp]
  have hb := (Complex.abs_re_le_norm _).trans
    (Bound.right hn (auxiliary_norm he i j) (hs.miss i j))
  rw [mul_sub,mul_one,auxiliary_active he hij,ev_sub,Complex.sub_re] at hb
  rw [physical,ite_eq_right hij]
  have hx := le_abs_self (w * ((ev ψ (auxiliary he i j)).re - (ev ψ (bare i j)).re))
  rw [abs_mul,hw,one_mul] at hx
  linarith only [hx,hb]

theorem physical_inside (hi : i ∈ I) (hj : j ∈ I) : WithinSites I (physical i j) := by
  intro J B hd hb
  have hh (k : Y) (hk : k ∈ I) (s t : Bool) : Commute B (bilinear ω k s k t) :=
    hb _ _ _ _ (disjoint_left.mp hd hk) (disjoint_left.mp hd hk)
  have hz (k : Y) (hk : k ∈ I) : Commute B (Zsite k) :=
    (hh k hk true true).sub_right (hh k hk false false)
  unfold physical
  split
  · exact (Commute.one_right _).smul_right _
  exact (((hz i hi).mul_right (hz j hj)).add_right
    ((((hh i hi true false).mul_right (hh j hj false true)).add_right
      ((hh j hj true false).mul_right (hh i hi false true))).smul_right _)).smul_right _

theorem bare_eq (hi : i ≠ j) :
    bare i j = sx ω i * sx ω j + sy ω i * sy ω j + sz ω i * sz ω j := by
  rw [bare,Zeq,Zeq,sx,sx,sy,sy]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,sub_mul,mul_sub,add_mul,mul_add,smul_add,smul_sub,
    plus_comm ω hi.symm]
  rw [show (-Complex.I/2)*(-Complex.I/2) = (-1/4:ℂ) by
    rw [div_mul_div_comm,neg_mul_neg,Complex.I_mul_I]; norm_num]
  module

theorem play_pair (hv : Decode Γ ω V) (f : Site N ↪ Y) (u v : Site N) :
    play (innerMap f) V (Torus.exchange u v) = auxiliary he (f u) (f v) := by
  have heq : Torus.exchange u v = (1/4:ℂ) • (1-exchange2 u v) := by
    rw [exchange2_spin,sub_sub_cancel,smul_smul]
    norm_num
  rw [heq,play_smul,play_difference,play_exchange he hv,auxiliary,
    show play (innerMap f) V 1 = 1 by rw [play,extend_one,hv.unit.one]]

end Seed
end Hubbard
