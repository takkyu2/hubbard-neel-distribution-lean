module

public import Hubbard.TorusSeam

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

def energyLink (he : Even (L+3)) (ψ : Ket Y) (i j : Y) :=
  2 * (ev ψ (effective ω (squareBox he) i j)).re

theorem link_abs (he : Even (L+3)) (hn : mass ψ = 1) (i j : Y) :
    |energyLink he ψ i j| ≤ 12 := by
  rw [energyLink,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht := (Complex.abs_re_le_norm (ev ψ (effective ω (squareBox he) i j))).trans
    ((Bound.unit hn _).trans (norm_effective ω (squareBox he) i j))
  linarith only [ht]

theorem partial_sum {ι : Type} [DecidableEq ι] {s t : Finset ι} (h : s ⊆ t) (q : ι → ℝ)
    (hq : ∀ i, |q i| ≤ 12) :
    |(∑ i ∈ t, q i) - ∑ i ∈ s, q i| ≤ (t \ s).card * (12:ℝ) := by
  rw [← sum_sdiff_eq_sub h]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => hq i)).trans_eq
  simp

theorem top_sum (he' : Even (N+3)) (hv : Decode Γ ω V) (f : Site N ↪ Y) (ψ : Ket Y) :
    (ev ψ (play (innerMap f) V (top he'))).re =
      ∑ e : Bond N, energyLink he ψ (f e.1) (f (tip (squareBox he') e)) := by
  have hh : top he' = ∑ e : Bond N, exchange2 e.1 (tip (squareBox he') e) := by
    simp only [top,spinBox,Pi.zero_apply,Complex.ofReal_zero,zero_smul,sum_const_zero,
      one_pow,Complex.ofReal_one,one_smul,zero_add]
  rw [hh,play_sum,ev_sum,Complex.re_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [play_exchange he hv,ev_smul,energyLink]
  simp

theorem part_sum (he : Even (L+3)) (ψ : Ket Y) (C : Finset (Bond L)) :
    2*(ev ψ (part he C (effective ω (squareBox he)))).re =
      ∑ e ∈ C, energyLink he ψ e.1 (tip (squareBox he) e) := by
  rw [LocalTurn.part,ev_sum,Complex.re_sum,mul_sum]
  rfl

theorem square_match (he' : Even (N+3)) (hv : Decode Γ ω V) (x : Y)
    (hN : N+3 ≤ L+3) :
    Match he (contact he univ (Tile.points x (N+3)))
      (play (innerMap (insertBox x hN)) V (top he')) (72*((N:ℝ)+3)) := by
  intro φ hn
  let C := contact he univ (Tile.points x (N+3))
  let f := insertBox x hN
  let g (e : Bond L) := energyLink he φ e.1 (tip Γ e)
  let g' (e : Bond N) := energyLink he φ (f e.1) (f (tip (squareBox he') e))
  have hx := partial_sum (mid_sub he he' x hN) g (fun _ => link_abs he hn _ _)
  have hy := partial_sum (subset_univ (univ \ seam N)) g' (fun _ => link_abs he hn _ _)
  have hh : ∑ e ∈ middle x hN, g e = ∑ e ∈ univ \ seam N, g' e := by
    rw [middle,sum_map]
    refine sum_congr rfl fun e he₀ => ?_
    dsimp only [g,g',f]
    rw [step_eq he he' x hN e (mem_sdiff.mp he₀).2]
    rfl
  rw [hh] at hx
  rw [show univ \ (univ \ seam N) = seam N by ext; simp] at hy
  have hu : ((C \ middle x hN).card:ℝ) + (seam N).card ≤ 6*((N:ℝ)+3) := by
    exact_mod_cast edge_loss he he' x hN
  rw [part_sum,top_sum he' hv]
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith only [hx,hy,hu]

end Seed
end Hubbard
