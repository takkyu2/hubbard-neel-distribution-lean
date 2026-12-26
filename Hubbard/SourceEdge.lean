module

public import Hubbard.KineticRotation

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

variable {v a : Site L → ℝ} {m : ℝ}

def source (v a : Y → ℝ) (i : Y) := (v i:ℂ) • Zsite i + (a i:ℂ) • Xsite Γ i

theorem source_in (v a : Y → ℝ) (i : Y) : Support.In ω {i} (source he v a i) := by
  have h : i ∈ ({i} : Finset Y) := Finset.mem_singleton_self _
  exact (((Support.occ ω h true).sub (Support.occ ω h false)).scale _).add
    ((((Support.bil ω h h true false).add (Support.bil ω h h false true)).scale _).scale _)

theorem norm_good {B : Operator Y} (i : Y) (ha : Bᴴ = B) (hs : B*B = good i) :
    ‖B‖ ≤ 1 := by
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self B
  rw [ha,hs] at hh
  nlinarith [Bound.proj (good_adj i) (good_sq i)]

theorem norm_source (v a : Y → ℝ) (i : Y) :
    ‖source he v a i‖ ≤ |v i| + |a i| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (norm_good i (Zadj i) (Zsq i)))
    (mul_le_of_le_one_right (abs_nonneg _) (norm_good i (Xadj Γ i) (Xsq Γ i)))

theorem gen_far {i j : Y} {F : Operator Y} {D : Finset Y}
    (h : Support.In ω D F) (hi : i ∉ D) (hj : j ∉ D) :
    Commute F (gen ω i j) := by
  refine gen_built ω i j _ (away_local h hi).symm (away_local h hj).symm ?_
  exact Commute.sum_right _ _ _ (fun b _ =>
    (h _ _ b b hi hj).add_right (h _ _ b b hj hi))

def Fields (r m : ℝ) (v a : Y → ℝ) :=
  ∀ i, |v i| + |a i| ≤ m*r^2

theorem source_edge (hm : 0 ≤ m) (hf : Fields r m v a) (e : Bond L) :
    ‖bracket (∑ i, source he v a i) (term he A₀ e)‖ ≤ 32*m*r^2 := by
  let D : Finset Y := {e.1,tip Γ e}
  have hh : (∑ i ∈ D, bracket (source he v a i) (term he A₀ e)) =
      ∑ i, bracket (source he v a i) (term he A₀ e) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp [D] at hi
    exact sub_eq_zero.mpr (gen_far (source_in he v a i)
      (by simpa using Ne.symm hi.1) (by simpa using Ne.symm hi.2)).eq
  rw [sum_bracket,← hh]
  have hc : (D.card:ℝ) ≤ 2 := by exact_mod_cast (Finset.card_le_two (a:=e.1) (b:=tip Γ e))
  refine (Bound.sum _ _ (r:=2*(m*r^2)*8) ?_).trans
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring))
  exact fun i _ => Bound.comm ((norm_source he v a i).trans (hf i)) (gen_norm ω _ _)

theorem field_shift (C : Finset (Bond L)) (hn : mass ψ = 1) (hr : 0 ≤ r)
    (hm : 0 ≤ m) (hf : Fields r m v a) :
    |Flow.obs ψ (part he C A₀) (∑ i, source he v a i) r -
      (ev ψ (∑ i, source he v a i)).re| ≤ 32*C.card*m*r^3 := by
  have hb : ‖bracket (∑ i, source he v a i) (part he C A₀)‖ ≤ C.card * (32*m*r^2) := by
    rw [part,bracket_sum]
    exact Bound.sum _ _ (fun e _ => source_edge he hm hf e)
  exact (Flow.shift hn (part_adj he C) _ hb r hr).trans_eq (by ring)

end LocalTurn
end Hubbard
