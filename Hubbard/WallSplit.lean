module

public import Hubbard.CapError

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

variable {v a : Site L → ℝ} {m d : ℝ}

variable {I : Finset (Site L)}

def awayField (I : Finset Y) (v : Y → ℝ) (i : Y) := if i ∈ I then 0 else v i

def insideZ (I : Finset Y) (v : Y → ℝ) :=
  ∑ i ∈ I, (v i:ℂ) • auxZ L i

theorem field_fees (S : Finset (Bond L)) (I : Finset Y) (hn : mass ψ = 1)
    (hm : 0 ≤ m) (hf : Fields r m v a) (hs : Sparse ψ p) :
    |(ev ψ (box he S r v a)).re -
      ((ev ψ (box he S r (awayField I v) a)).re + (ev ψ (insideZ I v)).re)| ≤
      I.card * (m*r^2 * (3*p)) := by
  have hx : (ev ψ (box he S r v a)).re - (ev ψ (box he S r (awayField I v) a)).re =
      ∑ i ∈ I, v i * (ev ψ (Zsite i)).re := by
    rw [← Complex.sub_re,← ev_sub,box,box,network_field_diff]
    trans ∑ i, if i ∈ I then v i * (ev ψ (Zsite i)).re else 0
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ I <;> simp [awayField,hi]
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [← sub_sub, hx,insideZ,ev_sum,Complex.re_sum]
  refine price_sum _ ?_
  intro i _
  rw [ev_smul,Complex.re_ofReal_mul,← mul_sub,abs_mul]
  exact mul_le_mul ((le_add_of_nonneg_right (abs_nonneg (a i))).trans (hf i))
    (z_cost i hn hs) (abs_nonneg _) (by positivity)

def bath (S : Finset (Bond L)) (I : Finset Y) (r : ℝ) (v a : Y → ℝ) :=
  box he (S \ contact he S I) r (awayField I v) a

def core (S : Finset (Bond L)) (I : Finset Y) (r : ℝ) (v : Y → ℝ) :=
  insideZ I v + ((r^2:ℝ):ℂ) • ∑ e ∈ contact he S I, cap he I e

def defectRate (c m : ℝ) := m + 130 + c*8

def chargeCost (c n m : ℝ) :=
  totalCost c (defectRate c m) m + 3*n*m*defectRate c m + 13*c*(16*c+defectRate c m)

def tolerance (c n m r d : ℝ) := chargeCost c n m*r^3 + 13*c*d*r^2

theorem cost_collect {c n m r d x y z b t f : ℝ}
    (h₁ : |x - (y + 2*r^2*t)| ≤ totalCost c (defectRate c m) m * r^3)
    (h₂ : |y - (z + f)| ≤ n*(m*r^2 * (3*(defectRate c m*r))))
    (h₃ : |2*t - b| ≤ c*(13*(d + 16*c*r + defectRate c m*r))) :
    |x - (z + (f + r^2*b))| ≤ tolerance c n m r d := by
  rw [abs_le] at h₁ h₂ h₃ ⊢
  unfold tolerance chargeCost
  constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃.1 (sq_nonneg r),
    mul_le_mul_of_nonneg_left h₃.2 (sq_nonneg r)]

structure Guarded (he : Even (L+3)) (S : Finset (Bond L)) (I : Finset (Site L))
    (r m d : ℝ) (v a : Site L → ℝ) : Prop where
  rate : 0 ≤ r
  size : 0 ≤ m
  gap : 0 ≤ d
  fields : Fields r m v a
  source : ∀ i, 0 ≤ a i
  inside : ∀ i ∈ I, a i = 0
  rim : Rim he (contact he S I) I (fun i => v i = 0 ∧ 0 < a i ∧ 8192*r^2 ≤ a i*d^2)

def Controlled (he : Even (L+3)) (S : Finset (Bond L)) (I : Finset (Site L))
    (r m d : ℝ) (ψ : Ket (Site L)) :=
  mass ψ = 1 ∧ Sparse ψ (defectRate (contact he S I).card m*r) ∧
    Rim he (contact he S I) I (fun i => Held he ψ i (d + 16*(contact he S I).card*r))

variable {he}

theorem Guarded.separate (h : Guarded he S I r m d v a) (hc : Controlled he S I r m d ψ) :
    |(ev (forward he (contact he S I) r *ᵥ ψ) (box he S r v a)).re -
      ((ev ψ (bath he S I r v a)).re + (ev ψ (core he S I r v)).re)| ≤
      tolerance (contact he S I).card I.card m r d := by
  obtain ⟨hn,hs,hw⟩ := hc
  have hm := h.size
  have hr := h.rate
  have hd := h.gap
  have hp : 0 ≤ defectRate (contact he S I).card m := by unfold defectRate; positivity
  have hC : contact he S I ⊆ S := Finset.inter_subset_left
  rw [core,ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul,bath]
  exact cost_collect (box_rotation he hC hn hr hp hs hm h.fields)
    (field_fees he _ I hn hm h.fields hs)
    (caps_error he hn hw (by positivity) hs (mul_nonneg hp hr))

end LocalTurn
end Hubbard
