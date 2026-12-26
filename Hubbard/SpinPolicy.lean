module

public import Hubbard.WindowFloor

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY hiding term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard
open XY.Square
namespace Seed
variable {L : ℕ} {ω : State} {F : Finset Cell} {a : ℝ}
  {ψ : Wave (Site L)}
open LocalTurn Electron Electron.Exchange Transverse
variable {M X : Type} [Fintype M] [Fintype X] {t δ : ℝ} {he : Even (L+3)}

def patch (F : Finset Cell) (A : X → X → Op M) (f : Cell → X) :=
  ((((F.card:ℝ)^2)⁻¹:ℝ):ℂ) • ∑ i ∈ F, ∑ j ∈ F,
    ((stagger i * stagger j:ℝ):ℂ) • A (f i) (f j)

def board (F : Finset Cell) (A : X → X → Op M) (f : Site L → X) :=
  ∑ x : Site L, patch F A (f ∘ shiftMap L x)

def observed (L : ℕ) (F : Finset Cell) := board F Torus.exchange (id : Site L → Site L)

theorem pair_adj (i j : X) : (Torus.exchange i j)ᴴ = Torus.exchange i j := by
  have h := exchange2_adj i j
  rw [exchange2_spin,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul,Complex.star_def,map_ofNat,sub_right_inj] at h
  exact smul_right_injective _ (by norm_num : (4:ℂ) ≠ 0) h

omit [Fintype M] [Fintype X] in
theorem board_adj (F : Finset Cell) (A : X → X → Op M)
    (h : ∀ i j, (A i j)ᴴ = A i j) (f : Site L → X) :
    (board F A f)ᴴ = board F A f := by
  simp only [board,patch,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,h]

theorem observed_value (F : Finset Cell) (hn : mass ψ = 1) :
    (ev ψ (observed L F)).re = XY.volume L * bulk F (averaged L ψ) := by
  simp only [observed,board,patch,Function.comp_apply,id_eq,ev_sum,ev_smul,Complex.re_sum,
    Complex.re_ofReal_mul,bulk,average_dot hn,div_eq_inv_mul]
  rw [← mul_sum,sum_comm (s:=univ)]
  conv_lhs =>
    arg 2
    enter [2,i]
    rw [sum_comm (s:=univ)]
  simp only [← mul_sum]
  rw [mul_left_comm (XY.volume L),mul_comm (XY.volume L)]
  congr 1
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun x _ =>
    by field_simp [(XY.volume_pos _).ne']

def top (he : Even (L+3)) := spinBox he univ 1 0

theorem top_value (he : Even (L+3)) (hn : mass ψ = 1) :
    (ev ψ (top he)).re = Fintype.card (Bond L) - 4 * Torus.heisForm ψ := by
  have hz : staggerField (0 : Site L → ℝ) = 0 := by funext i; simp [staggerField]
  simpa only [hz,Pi.zero_apply,zero_mul,sum_const_zero,zero_add,top] using spin_value he 0 hn

def Pays (he : Even (L+3)) (F : Finset Cell) (a δ : ℝ) :=
  best (top he - (δ:ℂ) • observed L F) ≤ best (top he) - δ*(a*XY.volume L)

theorem top_adj (he : Even (L+3)) : (top he).IsHermitian := spinBox_adj he _ _ _

theorem tested_adj (he : Even (L+3)) (δ : ℝ) (F : Finset Cell) :
    (top he - (δ:ℂ) • observed L F).IsHermitian := by
  apply (top_adj he).sub
  rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    observed,board_adj F _ pair_adj]

theorem pays (hF : F.Nonempty) (ha : a < R^2) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ ∀ L ≥ N, ∀ he : Even (L+3), Pays he F a δ := by
  obtain ⟨δ,N,hd,h⟩ := uniform_cost hF ha
  refine ⟨δ,N,hd,?_⟩
  intro l hl he
  obtain ⟨φ,hφ,hp⟩ := (highest_best (tested_adj he δ F)).attained
  obtain ⟨χ,hχ,hg,_⟩ := Torus.heis_ground he
  have ht := (highest_best (top_adj he)).test hχ
  have hh := mul_le_mul_of_nonneg_right (h l hl he φ hφ) (XY.volume_pos l).le
  rw [top_value he hχ] at ht
  rw [mul_assoc 4,sub_mul,div_mul_cancel₀ _ (XY.volume_pos l).ne'] at hh
  rw [div_eq_iff (XY.volume_pos l).ne'] at hg
  rw [Pays,← hp,ev_sub,ev_smul,Complex.sub_re,Complex.re_ofReal_mul,
    observed_value F hφ,top_value he hφ]
  linarith only [ht,hh,hg]

theorem play_difference (f : X ↪ Site L) (V : Operator (Site L)) (A B : Op X) :
    play (innerMap f) V (A-B) = play (innerMap f) V A - play (innerMap f) V B := by
  rw [play,extend_sub,act_sub]; rfl

theorem Pays.transplant {N : ℕ} (h : Pays he F a δ) {φ : Ket (Site N)}
    {V : Operator (Site N)} (hv : IsGate V) (f : Site L ↪ Site N) (hn : mass φ = 1) :
    δ * (a * XY.volume L - (ev φ (play (innerMap f) V (observed L F))).re) ≤
      best (top he) - (ev φ (play (innerMap f) V (top he))).re := by
  have hh := ((highest_best (tested_adj he δ F)).play_bound (innerMap f) hv hn).trans h
  rw [play_difference,play_smul,ev_sub,ev_smul,Complex.sub_re,Complex.re_ofReal_mul] at hh
  linarith only [hh]

end Seed
end Hubbard
