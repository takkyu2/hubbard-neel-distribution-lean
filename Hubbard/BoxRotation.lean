module

public import Hubbard.SourceEdge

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

def onBonds (S : Finset (Bond L)) (r : ℝ) (e : Bond L) (_ : Bool) :=
  if e ∈ S then r else 0

def box (S : Finset (Bond L)) (r : ℝ) (v a : Y → ℝ) :=
  network Γ 1 (onBonds S r) v a

theorem box_peak (S : Finset (Bond L)) (r : ℝ) (v a : Y → ℝ) :
    Peak (box he S r v a) (pressure (box he S r v a)) := network_peak ..

theorem box_uniform (r : ℝ) (v a : Y → ℝ) :
    pressure (box he Finset.univ r v a) = uniformP Γ r 1 v a := by
  have hu : onBonds (L:=L) Finset.univ r = fun _ _ => r := by
    funext e b
    simp [onBonds]
  rw [box,hu,uniformP]

theorem box_form (S : Finset (Bond L)) (r : ℝ) (v a : Y → ℝ) :
    box he S r v a = (r:ℂ) • part he S T₀ - penalty L + ∑ i, source he v a i := by
  have hx : (∑ e, corridor Γ (onBonds S r) e) = (r:ℂ) • part he S T₀ := by
    rw [part,Finset.smul_sum]
    refine (Finset.sum_subset (Finset.subset_univ S) (f:=corridor Γ (onBonds S r)) ?_).symm.trans ?_
    · intro e _ h
      simp [corridor,onBonds,h]
    apply Finset.sum_congr rfl
    intro e he'
    simp only [term,corridor,onBonds,he',ite_true,← Finset.smul_sum,Exchange.transfer]
  rw [box,network,hx]
  simp only [energyAt,source,Finset.sum_sub_distrib,← Finset.smul_sum,penalty,Charge.count]
  abel

def totalCost (c p m : ℝ) := cost c p + 32*c*m

theorem box_rotation (h : C ⊆ S) (hn : mass ψ = 1) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (hs : Sparse ψ (p*r)) (hm : 0 ≤ m) (hf : Fields r m v a) :
    |(ev (forward he C r *ᵥ ψ) (box he S r v a)).re -
      ((ev ψ (box he (S \ C) r v a)).re +
        2*r^2 * (ev ψ (part he C E₀)).re)| ≤ totalCost C.card p m * r^3 := by
  have ht := kinetic_rotation he h hn hr hp hs
  have hz := field_shift he C hn hr hm hf
  change |(ev (forward he C r *ᵥ ψ) _).re - _| ≤ _ at hz
  rw [box_form,box_form]
  simp only [ev_add,ev_sub,ev_smul,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul]
  rw [abs_le] at ht hz ⊢
  unfold totalCost
  constructor <;> linarith only [ht,hz]

theorem forward_diff (C : Finset (Bond L)) (hr : 0 ≤ r) :
    ‖forward he C r - 1‖ ≤ C.card * 8 * r := by
  let U := forward he C
  let A := part he C A₀
  have hd (x : ℝ) : HasDerivAt U (U x * A) x := hasDerivAt_exp_smul_const A x
  have hb (x : ℝ) : ‖U x * A‖ ≤ C.card * 8 := by
    refine (norm_mul_le _ _).trans ?_
    rw [show ‖U x‖ = 1 from Bound.gate (forward_gate he C x),one_mul]
    exact norm_part he C
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=fun x => U x * A) (C:=C.card*8) (fun x _ => (hd x).hasDerivWithinAt)
    (fun x _ => hb x) (convex_Icc ..) (Set.left_mem_Icc.mpr hr) (Set.right_mem_Icc.mpr hr)
  simpa only [U,forward,Flow.zero,sub_zero,Real.norm_of_nonneg hr] using hh

theorem forward_control (C : Finset (Bond L)) (hn : mass ψ = 1) (hr : 0 ≤ r)
    {F : Operator Y} {b : ℝ} (hf : ‖F‖ ≤ b) :
    ‖Bound.vector (F *ᵥ ψ)‖ ≤ ‖Bound.vector (F *ᵥ (forward he C r *ᵥ ψ))‖ +
      b * (C.card * 8 * r) := by
  have hh := Bound.on_unit hn (Bound.mul hf (forward_diff he C hr))
  rw [← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_sub] at hh
  let z := Bound.vector (F *ᵥ (forward he C r *ᵥ ψ))
  let w := Bound.vector (F *ᵥ ψ)
  change ‖z - w‖ ≤ _ at hh
  rw [norm_sub_rev] at hh
  exact (norm_le_norm_add_norm_sub' w z).trans (add_le_add le_rfl hh)

theorem backward_state (C : Finset (Bond L)) (r : ℝ) (hn : mass ψ = 1) :
    ∃ φ : Ket Y, mass φ = 1 ∧ forward he C r *ᵥ φ = ψ := by
  have hu := forward_gate he C r
  refine ⟨(forward he C r)ᴴ *ᵥ ψ,(act_norm hu.adj _).trans hn,?_⟩
  rw [Matrix.mulVec_mulVec,hu.rev,Matrix.one_mulVec]

theorem backward_sparse (C : Finset (Bond L)) (hn : mass ψ = 1) (hr : 0 ≤ r)
    (hs : Sparse (forward he C r *ᵥ ψ) (p*r)) :
    Sparse ψ ((p + C.card*8)*r) := by
  intro i
  have ht := forward_control he C hn hr (Bound.proj (bad_adj i) (bad_sq i))
  exact ht.trans ((add_le_add (hs i) le_rfl).trans_eq (by ring))

end LocalTurn
end Hubbard
