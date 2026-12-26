module

public import Hubbard.Records

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record


/-- Multiplicative weights on individual marks, with weight one on the idle step. -/
abbrev Mask (X : Type) := X × Bool → ℝ

def emission (b : Mask X) : Mark X → ℝ
  | none => 1
  | some p => b p

omit [Fintype X] in
theorem emission_mul (b c : Mask X) (p : Mark X) :
    emission (b*c) p = emission b p * emission c p := by
  cases p <;> simp [emission]

omit [Fintype X] in
theorem emission_one (p : Mark X) : emission (1 : Mask X) p = 1 := by
  cases p <;> rfl

def potential (b : Mask X) : Operator X :=
  ∑ p : X × Bool, ((b p:ℂ)-1) • cp (pin p.1 p.2)

theorem potential_one : potential (1 : Mask X) = 0 := by
  simp [potential]

variable (G : Lattice X) (t u e : ℝ)

def drive (b : Mask X) := -generator G t u e + ((u:ℂ)/2) • potential b
def cell (b : Mask X) (τ : ℝ) := Flow.U (drive G t u e b) τ

theorem drive_one : drive G t u e 1 = -generator G t u e := by simp [drive,potential_one]

theorem cell_one (τ : ℝ) : cell G t u e 1 τ = Flow.U (-generator G t u e) τ := by
  rw [cell,drive_one]

theorem one_step {h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) (b : Mask X) :
    paths (step G t u e h) (fun j => emission b j) =
      1 + h • drive G t u e b + (h*h) • cp (idle G t u e) := by
  have hp : paths (step G t u e h) (fun j => emission b j) -
      plain (step G t u e h) = (h:ℂ) • ((u:ℂ)/2) • potential b := by
    simp only [paths,plain_eq,Fintype.sum_option,emission,Complex.ofReal_one,one_smul,
      add_sub_add_left_eq_sub,step,cp_scaled _ _ (by positivity : 0 ≤ h*u/2),
      potential,Finset.smul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
    module
  rw [sub_eq_iff_eq_add.mp hp,plain_step G t u e hu hh,approx,drive,smul_add,Complex.coe_smul]
  abel

variable {J : Type} [Fintype J]

theorem histories (T : J → Op X) (c : J → ℂ) (n : ℕ) :
    paths (history T n) (fun f => ∏ i, c (f i)) = (paths T c)^n := by
  induction n with
  | zero => simp [paths,history,cp_one]
  | succ n ih =>
    rw [pow_succ',← ih,paths,paths,paths]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => J)).sum_comp
        (fun f => (∏ i, c (f i)) • cp (history T (n+1) f)),Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    change (∏ i, c ((Fin.cons j f : Fin (n+1) → J) i)) • cp (history T _ (Fin.cons j f)) = _
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,history,cp_mul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [mul_comm]

def factor (b : Mask X) (n : ℕ) (f : Fin n → Mark X) := ∏ i, emission b (f i)

omit [Fintype X] in
theorem factor_one (n : ℕ) (f : Fin n → Mark X) : factor 1 n f = 1 := by
  simp [factor,emission_one]

omit [Fintype X] in
theorem factor_mul (b c : Mask X) (n : ℕ) (f : Fin n → Mark X) :
    factor (b*c) n f = factor b n f * factor c n f := by
  simp only [factor,emission_mul,Finset.prod_mul_distrib]

theorem factor_limit {τ : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ τ) (b : Mask X) :
    Tendsto (fun n => paths (law G t u e τ n) (fun f => factor b n f))
      atTop (𝓝 (cell G t u e b τ)) := by
  let m (h : ℝ) := 1 + (τ*h) • drive G t u e b +
    ((τ*h)*(τ*h)) • cp (idle G t u e)
  have hd := (hasDerivAt_id' (0:ℝ)).const_mul τ
  have he : HasDerivAt m (τ • drive G t u e b) 0 := by
    simpa [m,Pi.add_def] using!
      (((hd.smul_const (drive G t u e b)).const_add 1).add
        ((hd.mul hd).smul_const (cp (idle G t u e))))
  apply (ProductLimit.product he (by simp [m])).congr
  intro n
  simp only [law,factor,Complex.ofReal_prod,histories _ (fun j => (emission b j:ℂ)),one_step G t u e hu
    (by positivity : 0 ≤ τ*(n:ℝ)⁻¹),m]

abbrev Schedule (X : Type) (m : ℕ) := Fin m → Mask X
abbrev Histories (X : Type) (m n : ℕ) := Fin m → Fin n → Mark X

def plan (m n : ℕ) (τ : ℝ) := history (law G t u e τ n) m
def action {m : ℕ} (b : Schedule X m) (τ : ℝ) :=
  (List.ofFn fun i => cell G t u e (b i) τ).prod

variable {m n : ℕ}
def profile (b : Schedule X m) (f : Histories X m n) : ℝ :=
  ∏ i, factor (b i) n (f i)

omit [Fintype X] in
theorem profile_one (f : Histories X m n) : profile 1 f = 1 := by
  simp [profile,factor_one]

omit [Fintype X] in
theorem profile_mul (b c : Schedule X m) (f : Histories X m n) :
    profile (b*c) f = profile b f * profile c f := by
  simp only [profile,Pi.mul_apply,factor_mul,Finset.prod_mul_distrib]

theorem history_paths (T : J → Op X) (w : Fin m → J → ℂ) :
    paths (history T m) (fun f => ∏ i, w i (f i)) =
      (List.ofFn fun i => paths T (w i)).prod := by
  induction m with
  | zero => simp [paths,history,cp_one]
  | succ m ih =>
    rw [List.ofFn_succ,List.prod_cons,← ih (fun i => w i.succ),paths,paths,paths]
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => J)).sum_comp
        (fun f => (∏ i, w i (f i)) • cp (history T (m+1) f)),Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    change (∏ i, w i ((Fin.cons j f : Fin (m+1) → J) i)) • cp (history T _ (Fin.cons j f)) = _
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,history,cp_mul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [mul_comm]

theorem schedule_limit {τ : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ τ) (b : Schedule X m) :
    Tendsto (fun n => paths (plan G t u e m n τ) (fun f => profile b f))
      atTop (𝓝 (action G t u e b τ)) := by
  simp only [plan,profile,Complex.ofReal_prod,
    history_paths (law G t u e τ _) (fun i f => (factor (b i) _ f:ℂ)),action]
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    exact (factor_limit G t u e hu ht (b 0)).mul (ih (fun i => b i.succ))

theorem action_one (m : ℕ) (τ : ℝ) :
    action G t u e (1 : Schedule X m) τ = Flow.U (-generator G t u e) (m*τ) := by
  induction m with
  | zero => simp [action,Flow.zero]
  | succ m ih =>
    simp only [action,Pi.one_apply,List.ofFn_succ,List.prod_cons,cell_one] at ih ⊢
    rw [ih,Nat.cast_succ,add_mul,one_mul,add_comm]
    let +nondep : NormedAlgebra ℚ (Op (Mode X)) := .restrictScalars ℚ ℝ _
    unfold Flow.U
    rw [add_smul,exp_add_of_commute]
    exact (Commute.refl _).smul_left _ |>.smul_right _

theorem plan_limit {τ : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ τ) (m : ℕ) :
    Tendsto (fun n => plain (plan G t u e m n τ))
      atTop (𝓝 (Flow.U (-generator G t u e) (m*τ))) := by
  simpa only [profile_one,action_one,Complex.ofReal_one,plain] using
    schedule_limit G t u e hu ht (1 : Schedule X m)

end Record
end Hubbard.Electron
