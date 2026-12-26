module

public import Hubbard.CAR

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix

namespace Hubbard.Fermion

variable {M : Type} [Fintype M]

variable (o : Order M) (d : Config M)

/-- Complement exactly the selected modes. -/
def complement (d σ : Config M) : Config M := fun i => if d i then !(σ i) else σ i

omit [Fintype M] in
theorem complement_twice (σ : Config M) : complement d (complement d σ) = σ := by
  funext i
  unfold complement
  cases d i <;> simp

def P : Op M := Matrix.of fun σ τ => if complement d σ = τ then 1 else 0

theorem P_action (ψ : Wave M) (σ : Config M) :
    (P d *ᵥ ψ) σ = ψ (complement d σ) := by
  simp [P,Matrix.mulVec,dotProduct]

theorem P_adj : (P d)ᴴ = P d := by
  ext i j : 1
  have he : complement d j = i ↔ complement d i = j :=
    ⟨by rintro rfl; rw [complement_twice],by rintro rfl; rw [complement_twice]⟩
  simp [P,he, Matrix.conjTranspose_apply,apply_ite (star : ℂ → ℂ)]

theorem P_gate : IsGate (P d) := by
  rw [IsGate,P_adj]
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [← Matrix.mulVec_mulVec,P_action,P_action,complement_twice,Matrix.one_mulVec]

def bit (i : M) (b : Bool) := if d i then !b else b

omit [Fintype M] in
theorem complement_update (σ : Config M) (i : M) (b : Bool) :
    complement d (Function.update σ i (!b)) = Function.update (complement d σ) i (!(bit d i b)) := by
  funext j
  by_cases he : j = i
  · subst j; cases hd : d i <;> simp [complement,hd,bit]
  simp [complement,Function.update_of_ne he]

theorem P_letter (i : M) (b : Bool) :
    ladder i b * P d = P d * ladder i (bit d i b) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ladder_apply,P_action,P_action,ladder_apply,
    complement_update]
  have he : complement d σ i = bit d i b ↔ σ i = b := by
    cases hd : d i <;> simp [complement,bit,hd]
  simp only [he]

theorem wave_complement {q : M → ℂ} (hq : Signs q) (σ : Config M) :
    wavePhase q (complement d σ) = wavePhase q d * wavePhase q σ := by
  simp only [wavePhase,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold complement
  cases d i <;> cases σ i <;> simp [hq i]

theorem P_sign {q : M → ℂ} (hq : Signs q) :
    act (P d) (D q) = wavePhase q d • D q := by
  rw [act,P_adj]
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,P_action,D_action,phased,P_action,
    complement_twice,wave_complement d hq,Matrix.smul_mulVec,D_action,Pi.smul_apply,phased,
    smul_eq_mul,mul_assoc]

theorem P_act_letter (i : M) (b : Bool) :
    act (P d) (ladder i b) = ladder i (bit d i b) := by
  rw [act,mul_assoc,P_letter,← mul_assoc,show (P d)ᴴ * P d = 1 from P_gate _,one_mul]

theorem P_c (i : M) (b : Bool) : act (P d) (c o i b) =
    wavePhase (before o i) d • c o i (bit d i b) := by
  rw [c,(P_gate d).act_mul,P_sign d (before_sign _ _),P_act_letter,Matrix.smul_mul,c]

theorem D_c {q : M → ℂ} (hq : Signs q) (i : M) (b : Bool) :
    act (D q) (c o i b) = q i • c o i b := by
  have he : act (D q) (ladder i b) = q i • ladder i b := by
    rw [act,mul_assoc,hq.letter,Matrix.mul_smul,← mul_assoc,
      show (D q)ᴴ * D q = 1 from hq.gate,one_mul]
  rw [c,hq.gate.act_mul,hq.gate.fixed (show Commute (D (before o i)) (D q) from D_comm ..),
    he,Matrix.mul_smul]

/-- The order-dependent sign corrects the Jordan–Wigner string of the complemented modes. -/
def correction (s : M → ℂ) (i : M) : ℂ := s i * wavePhase (before o i) d

def W (s : M → ℂ) : Op M := D (correction o d s) * P d

theorem correction_sign {s : M → ℂ} (h : Signs s) : Signs (correction o d s) := by
  intro i
  rw [correction,mul_mul_mul_comm,h i,(before_sign o i).wave d,one_mul]

theorem W_gate {s : M → ℂ} (h : Signs s) : IsGate (W o d s) :=
  (correction_sign o d h).gate.mul (P_gate d)

/-- Arbitrary partial particle–hole transform, including its signs, on the full Fock space. -/
theorem W_c {s : M → ℂ} (h : Signs s) (i : M) (b : Bool) :
    act (W o d s) (c o i b) = s i • c o i (bit d i b) := by
  rw [W,act_comp,D_c o (correction_sign _ _ h),act_smul,P_c,smul_smul,correction,mul_assoc,
    (before_sign o i).wave d,mul_one]

theorem W_action (s : M → ℂ) (ψ : Wave M) (σ : Config M) :
    (W o d s *ᵥ ψ) σ = wavePhase (correction o d s) σ * ψ (complement d σ) := by
  rw [W,← Matrix.mulVec_mulVec,D_action,phased,P_action]

end Hubbard.Fermion
