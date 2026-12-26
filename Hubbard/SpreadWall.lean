module

public import Hubbard.EmbeddedSpin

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

variable {I : Finset (Site L)}

variable {X : Type} [Fintype X] {f : X ↪ Site L} {V : Operator (Site L)}

theorem four_ends (W : Y → Operator Y) :
    ∑ e : Bond L, (W e.1 + W (tip Γ e)) = ∑ i, (4:ℂ) • W i := by
  have ht (b : Bool) : ∑ i, W ((squareBox he).next i b) = ∑ i, W i :=
    Equiv.sum_comp (Equiv.addRight (project L (step b))) W
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [tip,Finset.sum_add_distrib,ht,Fintype.sum_bool,← Finset.smul_sum]
  module

theorem inside_edges (I : Finset Y) (T : Y → Y → Operator Y) :
    (∑ e : Bond L, if e.1 ∈ I ∧ tip Γ e ∈ I then T e.1 (tip Γ e) else 0) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ b, if j = (squareBox he).next i b then T i j else 0 := by
  rw [Fintype.sum_prod_type]
  have hh : (∑ i ∈ I, ∑ j ∈ I, ∑ b, if j = (squareBox he).next i b then T i j else 0) =
      ∑ i, if i ∈ I then ∑ j ∈ I, ∑ b, if j = (squareBox he).next i b then T i j else 0
      else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [hh]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi,Finset.sum_comm (s:=I)]
    simp only [hi,true_and,Finset.sum_ite_eq',tip]
  simp [hi]

def correction (i j : Y) :=
  (2:ℂ) • E₀ i j - ((1 + auxX he i) + (1 + auxX he j))

theorem spread_caps (I : Finset Y) :
    (∑ e ∈ contact he Finset.univ I, cap he I e) =
    ∑ i ∈ I, ((4:ℂ) • (1+auxX he i) +
      ∑ j ∈ I, ∑ b, if j = (squareBox he).next i b then correction he i j else 0) := by
  let W (i : Y) := if i ∈ I then (1+auxX he i) else 0
  have hh : (∑ i, (4:ℂ) • W i) = ∑ i ∈ I, (4:ℂ) • (1+auxX he i) := by
    simp only [W,smul_ite,smul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [Finset.sum_add_distrib,← hh,← four_ends he,← inside_edges he,← Finset.sum_add_distrib,
    contact,Finset.univ_inter,Support.touch,Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hx : e.1 ∈ I <;> by_cases hy : tip Γ e ∈ I <;>
    simp [W,hx,hy,cap,correction,term]

def correction2 (s : X → ℝ) (x y : X) :=
  exchange2 x y - (endX (s x) x + endX (s y) y)

def interior (s : X → ℝ) (D : X → X → Bool → Prop) (r : ℝ) (u : X → ℝ) :=
  (∑ x, (u x:ℂ) • fieldZ x) + ((r^2:ℝ):ℂ) •
    ∑ x, ((4:ℂ) • endX (s x) x + ∑ y, ∑ b, if D x y b then correction2 s x y else 0)

theorem interior_adj (s : X → ℝ) (D : X → X → Bool → Prop) (r : ℝ) (u : X → ℝ) :
    (interior s D r u).IsHermitian := by
  simp only [Matrix.IsHermitian,interior,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum,Complex.star_def,Complex.conj_ofReal,map_ofNat,
    fieldZ_adj,endX_adj,apply_ite Matrix.conjTranspose,correction2,Matrix.conjTranspose_zero,
    Matrix.conjTranspose_sub,exchange2_adj]

structure Chart (he : Even (L+3)) (I : Finset (Site L)) (f : X ↪ Site L)
    (s : X → ℝ) (D : X → X → Bool → Prop) : Prop where
  full : I = Finset.univ.map f
  sign : ∀ x, (squareBox he).sign (f x) = s x
  edge : ∀ x y b, D x y b ↔ f y = (squareBox he).next (f x) b

variable {s u : X → ℝ} {D : X → X → Bool → Prop}

theorem play_smul (f : X ↪ Y) (V : Operator Y) (z : ℂ) (A : Op X) :
    play (innerMap f) V (z • A) = z • play (innerMap f) V A := by
  simp only [play,extend_smul,act_smul]

theorem play_add (f : X ↪ Y) (V : Operator Y) (A B : Op X) :
    play (innerMap f) V (A+B) = play (innerMap f) V A + play (innerMap f) V B := by
  simp only [play,extend_add,act_add]

theorem play_sum {ι : Type} (f : X ↪ Y) (V : Operator Y) (J : Finset ι) (F : ι → Op X) :
    play (innerMap f) V (∑ i ∈ J, F i) = ∑ i ∈ J, play (innerMap f) V (F i) := by
  simp only [play,extend_sum,act_sum]

end LocalTurn
end Hubbard
