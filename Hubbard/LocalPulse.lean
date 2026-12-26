module

public import Hubbard.ElectronicTest
public import Hubbard.WeakSpin

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


open Support
variable {i : X} {S : Finset X}
open ChargeFlow
variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {r e T P u : ℝ} {m N n l : ℕ} {B₀ : Operator (Site L)} {F : Finset (Site L)}
local notation "Λ" => squareBox he



theorem aligned_generator (hi : In ω F B₀) (ha : Aligned B₀)
    (he : Even (L+3)) (r e : ℝ) :
    bracket (K he ω r e) B₀ =
    (-r) • ∑ d ∈ touch he F, bracket (Exchange.transfer ω d.1 (tip (squareBox he) d)) B₀ := by
  have hg : Commute (atomic (Site L)) B₀ :=
    (Commute.sum_left _ _ _ fun i _ => ha i).smul_left _
  have hx : Commute ((e:ℂ) • (1:Operator (Site L))) B₀ := (Commute.one_left _).smul_left _
  rw [K,centered_eq,Current.left_sub,Current.left_sub,show bracket (atomic (Site L)) B₀ = 0
    from sub_eq_zero.mpr hg,show bracket ((e:ℂ) • (1:Operator (Site L))) B₀ = 0
    from sub_eq_zero.mpr hx,Current.left_smul,Complex.coe_smul,← sum_transfer ω (squareBox he),
    Exchange.sum,sum_bracket,sub_zero,zero_sub,neg_smul]
  congr 2
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro d _ hd
  simp only [touch,Finset.mem_filter,Finset.mem_univ,true_and,not_or] at hd
  have hl (s : Bool) : Commute B₀ (link ω d.1 (tip (squareBox he) d) s) :=
    (hi _ _ _ _ hd.1 hd.2).add_right (hi _ _ _ _ hd.2 hd.1)
  exact sub_eq_zero.mpr (Commute.sum_right _ _ _ (fun s _ => hl s)).symm



variable (he ω) in
def pulse (B : Operator (Site L)) (d : Bond L) :=
  (1/8:ℝ) • bracket (Exchange.transfer ω d.1 (tip (squareBox he) d)) B

theorem Test.pulse (h : Test ω m B₀) (ha : Aligned B₀) (he : Even (L+3)) (d : Bond L) :
    Fast ω (m+2) (Charge.pulse he ω B₀ d) := by
  obtain ⟨F,hF,hs⟩ := h.support
  let i := d.1
  let j := tip (squareBox he) d
  let U := insert i (insert j F)
  have hU : F ⊆ U := Finset.Subset.trans (Finset.subset_insert ..) (Finset.subset_insert ..)
  have hc : U.card ≤ m+2 := by
    have h₁ := Finset.card_insert_le i (insert j F)
    have h₂ := Finset.card_insert_le j F
    dsimp [U]
    omega
  have hu : In ω U (Charge.pulse he ω B₀ d) := local_scale
    ((local_transfer ω (i:=i) (j:=j) (by simp [U]) (by simp [U])).comm (hs.mono hU)) _
  have hd : i ≠ j := (squareBox he).ne _ _
  refine ⟨⟨((transfer_parity ω hd).comm h.parity).scale _,?_,U,hc,hu⟩,
    i,?_,U,hc,by simp [U],hu⟩
  · rw [Charge.pulse,norm_smul,Real.norm_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (Bound.comm (transfer_norm ω _ _) h.bound)
      (by norm_num : (0:ℝ) ≤ 1/8)).trans (by norm_num)
  rw [Charge.pulse,Flips,mul_smul_comm,smul_mul_assoc,← smul_add,
    (transfer_flip ω hd).bracket (ha _)]



theorem Test.expand (h : Test ω m B₀) (ha : Aligned B₀) (he : Even (L+3))
    (r e u P : ℝ) (hu : 0 ≤ u) (hp : 32*(m:ℝ) ≤ P) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (v : J → Operator (Site L)),
      (∀ j, Fast ω (m+2) (v j)) ∧ (∑ j, |c j|) ≤ u*(|r| * P) ∧
      u • bracket (K he ω r e) B₀ = ∑ j, c j • v j := by
  obtain ⟨S,hS,hs⟩ := h.support
  let D := touch he S
  let J := ↥D
  refine ⟨J,inferInstance,(fun _ => u * (-r) * 8),(fun d => Charge.pulse he ω B₀ d),
    fun d => h.pulse ha he d,?_,?_⟩
  · have hc : (Fintype.card J:ℝ) ≤ (m:ℝ)*4 := by
      change (Fintype.card ↥D:ℝ) ≤ _
      rw [Fintype.card_coe]
      exact_mod_cast (show D.card ≤ m*4 from (touch_le he S).trans (by omega))
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,abs_mul,abs_mul,abs_neg,
      abs_of_nonneg hu,abs_of_pos (by norm_num : (0:ℝ)<8)]
    calc
      _ = u*(|r| * (8*(Fintype.card J:ℝ))) := by ring
      _ ≤ u*(|r| * P) := by gcongr;linarith
  rw [aligned_generator hs ha he,smul_smul]
  rw [← Finset.smul_sum,Finset.sum_coe_sort]
  simp only [Charge.pulse,← Finset.smul_sum,smul_smul]
  congr 1
  ring


end Charge
end Hubbard.Electron
