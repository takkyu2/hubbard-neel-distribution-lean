module

public import Hubbard.PartialBond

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

def penalty (L : ℕ) := ((1/2:ℝ):ℂ) • Charge.count (Site L)

theorem charge_pair {i j : Y} (h : i ≠ j) :
    bracket (penalty L) (gen ω i j) = excite ω i j := by
  have hl := create_level ω h
  have hr := hl.adjoint
  rw [Level] at hl hr
  rw [penalty,gen,excite,show ∀ (z : ℂ) (A B : Operator Y),
    bracket (z • A) B = z • bracket A B by
      intros; rw [bracket,bracket,Matrix.smul_mul,Matrix.mul_smul,smul_sub],
    bracket_sub,hl,hr]
  push_cast
  module

theorem sparse_price (hs : Sparse ψ p) (i : Y) : (ev ψ (bad i)).re ≤ p^2 := by
  rw [← mass_proj ψ (bad_adj i) (bad_sq i),← Bound.vec_mass]
  exact pow_le_pow_left₀ (norm_nonneg _) (hs i) _

theorem penalty_comm (C : Finset (Bond L)) :
    bracket (penalty L) (part he C A₀) = part he C C₀ := by
  rw [part,part,bracket_sum]
  exact Finset.sum_congr rfl (fun e _ => charge_pair ((squareBox he).ne _ _))

theorem part_adj (C : Finset (Bond L)) :
    (part he C A₀)ᴴ = -part he C A₀ := by
  simp only [part,term,Matrix.conjTranspose_sum,gen_adj,Finset.sum_neg_distrib]

theorem norm_part (C : Finset (Bond L)) :
    ‖part he C A₀‖ ≤ C.card * 8 :=
  Bound.sum _ _ (fun _ _ => gen_norm ω _ _)

theorem norm_comm (S C : Finset (Bond L)) (ha : OddBond ω A) :
    ‖bracket (part he S A) (part he C A₀)‖ ≤ C.card * 1024 := by
  rw [part_comm he S C ha.built]
  apply Bound.sum
  intro e _
  have hc : ((near he e ∩ S).card:ℝ) ≤ 8 :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans (card_near he e)
  refine (Bound.sum _ _ (r:=128) ?_).trans (by linarith only [hc])
  exact fun f _ => (Bound.comm (ha.bound _ _) (gen_norm ω _ _)).trans_eq (by norm_num)

theorem norm_double (S C : Finset (Bond L)) (ha : OddBond ω A) :
    ‖bracket (bracket (part he S A) (part he C A₀)) (part he C A₀)‖ ≤
      16384 * (C.card:ℝ)^2 :=
  (Bound.comm (norm_comm he S C ha) (norm_part he C)).trans_eq (by ring)

theorem missing_hop (h : C ⊆ S) (hs : Sparse ψ p) :
    |(ev ψ (part he S T₀)).re - (ev ψ (part he (S \ C) T₀)).re -
      (ev ψ (part he C C₀)).re| ≤ C.card * (8*p^2) := by
  have hx : part he S T₀ = part he (S \ C) T₀ + part he C T₀ := (Finset.sum_sdiff h).symm
  rw [hx,ev_add,Complex.add_re,add_sub_cancel_left,part,part,ev_sum,ev_sum,
    Complex.re_sum,Complex.re_sum]
  apply price_sum
  intro e _
  have hb := (Complex.abs_re_le_norm _).trans (rest_bound ω ψ
    (show e.1 ≠ tip Γ e from (squareBox he).ne _ _))
  rw [rest,ev_sub,Complex.sub_re] at hb
  exact hb.trans (by linarith only [sparse_price hs e.1,sparse_price hs (tip Γ e)])

def cost (c p : ℝ) := 32768*c^2 + 7680*c*p + 8*c*p^2

theorem kinetic_collect {c r p T D t d s f b u v : ℝ} (hr : 0 ≤ r)
    (h₁ : |T - t - r*u| ≤ 16384*c^2*r^2)
    (h₂ : |D - d - r*f - r^2/2*v| ≤ 16384*c^2*r^3)
    (h₃ : |u - 4*b| ≤ c * (5120*(p*r)))
    (h₄ : |v - 4*b| ≤ c * (5120*(p*r)))
    (h₅ : |t - s - f| ≤ c * (8*(p*r)^2)) :
    |r*T - D - (r*s - d + 2*r^2*b)| ≤ cost c p * r^3 := by
  have h := sq_nonneg r
  rw [abs_le] at h₁ h₂ h₃ h₄ h₅ ⊢
  unfold cost
  constructor <;> linarith only [h₂,
    mul_le_mul_of_nonneg_left h₁.1 hr,mul_le_mul_of_nonneg_left h₁.2 hr,
    mul_le_mul_of_nonneg_left h₃.1 h,mul_le_mul_of_nonneg_left h₃.2 h,
    mul_le_mul_of_nonneg_left h₄.1 h,mul_le_mul_of_nonneg_left h₄.2 h,
    mul_le_mul_of_nonneg_left h₅.1 hr,mul_le_mul_of_nonneg_left h₅.2 hr]

def forward (C : Finset (Bond L)) (r : ℝ) := Flow.U (part he C A₀) r

theorem forward_gate (C : Finset (Bond L)) (r : ℝ) : IsGate (forward he C r) :=
  Flow.gate (part_adj he C) r

theorem kinetic_rotation (h : C ⊆ S) (hn : mass ψ = 1) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (hs : Sparse ψ (p*r)) :
    |r * (ev (forward he C r *ᵥ ψ) (part he S T₀)).re -
      (ev (forward he C r *ᵥ ψ) (penalty L)).re -
      (r * (ev ψ (part he (S \ C) T₀)).re - (ev ψ (penalty L)).re +
        2*r^2 * (ev ψ (part he C E₀)).re)| ≤ cost C.card p * r^3 := by
  have ha := part_adj he C
  have ht := Flow.first hn ha _ (norm_double he S C (odd_transfer ω)) r hr
  have hd : ‖bracket (bracket (bracket (penalty L) (part he C A₀))
      (part he C A₀)) (part he C A₀)‖ ≤ 16384 * (C.card:ℝ)^2 := by
    rw [penalty_comm]
    exact norm_double he C C (odd_excite ω)
  have hh := Flow.second hn ha _ hd r hr
  rw [penalty_comm] at hh
  exact kinetic_collect hr ht hh (comm_hop he h hs hn (mul_nonneg hp hr))
    (comm_excitation he C hs hn (mul_nonneg hp hr)) (missing_hop he h hs)

end LocalTurn
end Hubbard
