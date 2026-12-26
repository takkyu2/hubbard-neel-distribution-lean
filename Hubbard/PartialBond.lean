module

public import Hubbard.WallChange
public import Hubbard.Parity
public import Hubbard.Sparse
public import Hubbard.ChargeEdges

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

theorem rest_bracket (hs : Sparse ψ p) (hn : mass ψ = 1) (e f : Bond L) :
    |(ev ψ (bracket (term he (rest ω) e) (term he (gen ω) f))).re| ≤ 384*p := by
  let P := 1-active e.1 (tip Γ e)
  let W := term he (rest ω) e
  let J := term he (gen ω) f
  have hP : P*P=P := by simp [P,mul_sub,sub_mul,active_sq]
  have hW : W = P * term he (transfer ω) e * P := rest_eq ω ((squareBox he).ne _ _)
  have hl : P * W = W := by rw [hW,← mul_assoc,← mul_assoc,hP]
  have hr : W * P = W := by rw [hW,mul_assoc _ P P,hP]
  have hb : ‖W‖ ≤ 12 :=
    (Bound.sub (transfer_norm ω _ _) (excite_norm ω _ _)).trans_eq (by norm_num)
  have hj : ‖J‖ ≤ 8 := gen_norm ω _ _
  have hu := Bound.left hn (Bound.mul hb hj) (P:=P)
    (by simp [P,active_adj]) (hs.miss _ _)
  have hv := Bound.right hn (Bound.mul hj hb) (P:=P) (hs.miss _ _)
  rw [← mul_assoc,hl] at hu
  rw [mul_assoc,hr] at hv
  apply (Complex.abs_re_le_norm _).trans
  rw [bracket,ev_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hu hv).trans_eq (by ring))

def part (C : Finset (Bond L)) (A : Y → Y → Operator Y) :=
  ∑ e ∈ C, term he A e

local notation "T₀" => transfer ω
local notation "A₀" => gen ω
local notation "C₀" => excite ω
local notation "E₀" => effective ω Γ
variable {A : Site L → Site L → Operator (Site L)}

theorem part_comm (S C : Finset (Bond L)) (ha : ∀ i j, Built ω i j (A i j)) :
    bracket (part he S A) (part he C A₀) =
      ∑ e ∈ C, ∑ f ∈ near he e ∩ S, bracket (term he A f) (term he A₀ e) := by
  rw [part,part,bracket_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sum_bracket]
  symm
  apply Finset.sum_subset Finset.inter_subset_right
  intro f hf h
  exact sub_eq_zero.mpr (far he (fun hh => h (Finset.mem_inter.mpr ⟨hh,hf⟩))
    (gen_built ω _ _) (ha _ _)).symm.eq

theorem price_sum {ι : Type} (s : Finset ι) {f g : ι → ℝ} {b : ℝ}
    (h : ∀ i ∈ s, |f i - g i| ≤ b) :
    |∑ i ∈ s, f i - ∑ i ∈ s, g i| ≤ s.card * b := by
  rw [← Finset.sum_sub_distrib]
  have hh := Finset.sum_le_card_nsmul s _ _ h
  rw [nsmul_eq_mul] at hh
  exact (Finset.abs_sum_le_sum_abs _ _).trans hh

theorem small_row (h : C ⊆ S) (hp : 0 ≤ p)
    (hw : ∀ e f : Bond L, |(ev ψ (bracket (term he A f) (term he A₀ e))).re -
      (if e=f then 4 * (ev ψ (term he E₀ e)).re else 0)| ≤ 640*p)
    (ha : ∀ i j, Built ω i j (A i j)) :
    |(ev ψ (bracket (part he S A) (part he C A₀))).re -
      4 * (ev ψ (part he C E₀)).re| ≤ C.card * (5120*p) := by
  rw [part_comm he _ _ ha,part,ev_sum,ev_sum,Complex.re_sum,Complex.re_sum,Finset.mul_sum]
  apply price_sum
  intro e he'
  have hh := price_sum (near he e ∩ S) (fun f _ => hw e f)
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_inter.mpr ⟨near_self he e,h he'⟩)] at hh
  rw [ev_sum,Complex.re_sum]
  have hc : ((near he e ∩ S).card:ℝ) ≤ 8 :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans (card_near he e)
  exact hh.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring))

theorem excitation_row (hs : Sparse ψ p) (hn : mass ψ = 1) (hp : 0 ≤ p)
    (e f : Bond L) :
    |(ev ψ (bracket (term he C₀ f) (term he A₀ e))).re -
      (if e=f then 4 * (ev ψ (term he E₀ e)).re else 0)| ≤ 256*p := by
  by_cases h : e=f
  · subst f
    rw [ite_eq_left rfl]
    exact (hs.diagonal ω Γ hn ((squareBox he).ne _ _)).trans (by linarith)
  rw [ite_eq_right h,sub_zero]
  exact hs.off ω hn ((squareBox he).ne _ _) (unmatched he (Ne.symm h))

theorem hop_row (hs : Sparse ψ p) (hn : mass ψ = 1) (hp : 0 ≤ p)
    (e f : Bond L) :
    |(ev ψ (bracket (term he T₀ f) (term he A₀ e))).re -
      (if e=f then 4 * (ev ψ (term he E₀ e)).re else 0)| ≤ 640*p := by
  have hx := rest_bracket he hs hn f e
  have h : bracket (term he (rest ω) f) (term he A₀ e) =
      bracket (term he T₀ f) (term he A₀ e) - bracket (term he C₀ f) (term he A₀ e) := by
    unfold term rest bracket
    noncomm_ring
  rw [h,ev_sub,Complex.sub_re] at hx
  have hc := excitation_row he hs hn hp e f
  rw [abs_le] at hx hc ⊢
  constructor <;> linarith only [hx,hc]

theorem comm_excitation (C : Finset (Bond L))
    (hs : Sparse ψ p) (hn : mass ψ = 1) (hp : 0 ≤ p) :
    |(ev ψ (bracket (part he C C₀) (part he C A₀))).re -
      4 * (ev ψ (part he C E₀)).re| ≤ C.card * (5120*p) := by
  exact small_row he (Finset.Subset.refl _) hp
    (fun e f => (excitation_row he hs hn hp e f).trans (by linarith)) (excite_built ω)

theorem comm_hop (h : C ⊆ S)
    (hs : Sparse ψ p) (hn : mass ψ = 1) (hp : 0 ≤ p) :
    |(ev ψ (bracket (part he S T₀) (part he C A₀))).re -
      4 * (ev ψ (part he C E₀)).re| ≤ C.card * (5120*p) :=
  small_row he h hp (hop_row he hs hn hp) (transfer_built ω)

end LocalTurn
end Hubbard
