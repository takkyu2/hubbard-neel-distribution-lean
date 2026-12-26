module

public import Hubbard.HopCost

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
open Mask
variable {o} {G : Lattice X} {d m n : ℕ}

variable {b b' c : ℝ}



theorem Spend.add (h : Spend o G S d A b) (g : Spend o G S d B c) :
    Spend o G S d (A+B) (b+c) := by
  obtain ⟨I,F,w,a,hw,ha,rfl⟩ := h
  obtain ⟨J,D,v,z,hv,hz,rfl⟩ := g
  refine ⟨I ⊕ J,inferInstance,Sum.elim w v,Sum.elim a z,?_,?_,?_⟩
  · exact fun i => Sum.rec hw hv i
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using add_le_add ha hz
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem Spend.sub (h : Spend o G S d A b) (g : Spend o G S d B c) :
    Spend o G S d (A-B) (b+c) := by
  rw [sub_eq_add_neg];exact h.add g.neg

theorem Spend.mul (h : Spend o G S m A b) (g : Spend o G S n B c) :
    Spend o G S (m+n) (A*B) (b*c) := by
  have hb := h.nonneg
  obtain ⟨I,F,w,a,hw,ha,rfl⟩ := h
  obtain ⟨J,D,v,z,hv,hz,rfl⟩ := g
  refine ⟨I × J,inferInstance,fun i => w i.1 * v i.2,fun i => a i.1 * z i.2,?_,?_,?_⟩
  · rintro ⟨i,l⟩
    obtain ⟨k,hk,H⟩ := hw i
    obtain ⟨p,hp,P⟩ := hv l
    exact ⟨k+p,Nat.add_le_add hk hp,H.mul P⟩
  · simp only [Fintype.sum_prod_type,abs_mul,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul ha hz (by positivity) hb
  rw [Finset.sum_mul]
  simp only [Fintype.sum_prod_type,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm (a i)]

theorem Spend.comm (h : Spend o G S m A b) (g : Spend o G S n B c) :
    Spend o G S (m+n) (bracket A B) (2*b*c) := by
  have he := g.mul h
  rw [Nat.add_comm n,mul_comm c] at he
  exact ((h.mul g).sub he).bound (by linarith)



theorem Spend.norm_map {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (h : Spend o G S d A b) (W : Operator X →ₗ[ℝ] Y) (hc : 0 ≤ c)
    (H : ∀ m ≤ d, ∀ B, Circuit o G S m B → ‖W B‖ ≤ c) : ‖W A‖ ≤ b*c := by
  obtain ⟨I,F,w,a,hw,ha,rfl⟩ := h
  rw [map_sum]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ha hc))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨n,hn,h⟩ := hw i
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (H n hn _ h) (abs_nonneg _)

theorem Spend.norm (h : Spend o G S d A b) : ‖A‖ ≤ b := by
  simpa only [LinearMap.id_apply,mul_one] using h.norm_map LinearMap.id
    (zero_le_one' ℝ) (fun _ _ _ g => g.boundary.2.1)


end Charge
end Hubbard.Electron
