module

public import Hubbard.Tests
public import Hubbard.ClockWords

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


/-- Change the sign of every occurrence of one specified branch. -/
def negative (p : X × Bool) : Mask X := fun q => if q = p then -1 else 1

theorem neg_potential (p : X × Bool) : potential (negative p) = (-2:ℂ) • cp (pin p.1 p.2) := by
  rw [potential,Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · norm_num [negative]
  intro q _ hn
  simp [negative,hn]

namespace Test

variable {m n : ℕ}

def shift (h : m = n) (F : Test X m) : Test X n := h ▸ F

omit [Fintype X] in
theorem var_shift (h : m = n) (F : Test X m) :
    (F.shift h).variation = F.variation := by subst n; rfl

theorem out_shift (G : Lattice X) (t u e τ : ℝ) (h : m = n) (F : Test X m) :
    (F.shift h).output G t u e τ = F.output G t u e τ := by subst n; rfl

def blend {I : Type} [Fintype I] (a : I → ℝ) (F : I → Test X m) : Test X m :=
  ⟨Σ i, (F i).I,inferInstance,fun i => a i.1 * (F i.1).coeff i.2,
    fun i => (F i.1).mask i.2⟩

omit [Fintype X] in
theorem var_blend {I : Type} [Fintype I] (a : I → ℝ) (F : I → Test X m) :
    (blend a F).variation = ∑ i, |a i| * (F i).variation := by
  unfold variation blend
  dsimp only
  simp only [Fintype.sum_sigma,abs_mul,Finset.mul_sum]

theorem out_blend (G : Lattice X) (t u e τ : ℝ) {I : Type} [Fintype I]
    (a : I → ℝ) (F : I → Test X m) :
    (blend a F).output G t u e τ = ∑ i, (a i:ℂ) • (F i).output G t u e τ := by
  unfold output blend
  dsimp only
  simp only [Fintype.sum_sigma,Complex.ofReal_mul,Finset.smul_sum,smul_smul]

def short (b : Mask X) : Test X 1 := unit fun _ => b

def diff (F H : Test X m) := F.plus (H.scale (-1))

omit [Fintype X] in
theorem var_diff (F H : Test X m) :
    (F.diff H).variation = F.variation + H.variation := by
  simp [diff,var_plus,var_scale]

theorem out_diff (G : Lattice X) (t u e τ : ℝ) (F H : Test X m) :
    (F.diff H).output G t u e τ = F.output G t u e τ - H.output G t u e τ := by
  simp [diff,out_plus,out_scale,sub_eq_add_neg]

theorem out_short (G : Lattice X) (t u e τ : ℝ) (b : Mask X) :
    (short b).output G t u e τ = cell G t u e b τ := by
  rw [short,out_unit,action,List.ofFn_succ]
  simp

open Current

def echo (i : X) (u τ : ℝ) : Test X 1 :=
  ((short (negative (i,false))).diff (short (negative (i,true)))).scale (τ⁻¹ * u⁻¹)

def probe (p : Slot X) (u τ : ℝ) : Test X 2 :=
  let Q := echo p.1 u τ
  let I := short (1 : Mask X)
  if p.2 then ((Q.follow I).diff (I.follow Q)).scale τ⁻¹ else Q.follow I

variable (G : Lattice X) (t u e : ℝ)

theorem drive_neg (i : X) :
    drive G t u e (negative (i,false)) - drive G t u e (negative (i,true)) = u • ringZ i := by
  simp only [drive,neg_potential,ringZ,← Complex.coe_smul,smul_smul]
  module

theorem cell_tangent (b : Mask X) :
    HasDerivAt (cell G t u e b) (drive G t u e b) 0 := by
  simpa [cell,Flow.U] using! hasDerivAt_exp_smul_const (drive G t u e b) (0:ℝ)

theorem echo_limit (hu : 0 < u) (i : X) :
    Tendsto (fun τ => (echo i u τ).output G t u e τ) (𝓝[≠] (0:ℝ)) (𝓝 (ringZ i)) := by
  have hd := (cell_tangent G t u e (negative (i,false))).sub
    (cell_tangent G t u e (negative (i,true)))
  have hh := hd.tendsto_slope_zero.const_smul u⁻¹
  have he (b : Mask X) : cell G t u e b 0 = 1 := Flow.zero _
  simp only [Pi.sub_apply,zero_add,he,sub_self,sub_zero,drive_neg,smul_smul,
    inv_mul_cancel₀ hu.ne',one_smul] at hh
  refine hh.congr fun τ => ?_
  rw [echo,out_scale,out_diff,out_short,out_short,Complex.coe_smul,mul_comm]

theorem probe_limit (hu : 0 < u) (p : Slot X) :
    Tendsto (fun τ => (probe p u τ).output G t u e τ) (𝓝[≠] (0:ℝ))
      (𝓝 (generators G t u e p)) := by
  have he := echo_limit G t u e hu p.1
  have hz : cell G t u e 1 0 = 1 := Flow.zero _
  have hd := cell_tangent G t u e 1
  have hd' := hd.tendsto_slope_zero
  simp only [drive_one,zero_add,hz] at hd'
  by_cases h : p.2 = true
  · have hk := (he.mul hd').sub (hd'.mul he)
    simp only [mul_neg,neg_mul,neg_sub_neg] at hk
    rw [generators,ite_eq_left h]
    refine hk.congr' ?_
    filter_upwards with τ
    simp only [probe,h,ite_true,out_scale,out_diff,out_follow,out_short,Complex.coe_smul,
      Matrix.smul_mul,Matrix.mul_smul,mul_sub,sub_mul,mul_one,one_mul,← smul_sub,sub_sub_sub_cancel_right]
  have ht := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  simpa only [probe,h,Bool.false_eq_true,ite_false,out_follow,out_short,hz,mul_one,generators] using he.mul ht

omit [Fintype X] in
theorem probe_cost (hu : 0 < u) {τ : ℝ} (ht : 0 < τ) (p : Slot X) :
    (probe p u τ).variation ≤ (4/(τ*u)) * (τ⁻¹)^(if p.2 then 1 else 0 : ℕ) := by
  unfold probe
  split <;>
    simp [echo,short,var_unit,var_scale,var_diff,var_follow,abs_of_pos hu,abs_of_pos ht]
  · exact le_of_eq (by ring)
  field_simp
  norm_num

/-- All masks use signs and only query branches in the specified set. -/
def Local (Ω : Set X) (F : Test X m) : Prop :=
  ∀ i l p, |F.mask i l p| = 1 ∧ (p.1 ∉ Ω → F.mask i l p = 1)

omit [Fintype X] in
theorem Local.read_le {Ω : Set X} {F : Test X m} (h : F.Local Ω) (f : Histories X m n) :
    |F.read f| ≤ F.variation := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have he (l : Fin m) (q : Mark X) : |emission (F.mask i l) q| = 1 := by
    cases q with
    | none => exact abs_one
    | some p => exact (h i l p).1
  simp [abs_mul,profile,factor,Finset.abs_prod,he]

omit [Fintype X] in
theorem Local.shift {Ω : Set X} {F : Test X m} (h : F.Local Ω) (he : m = n) :
    (F.shift he).Local Ω := by subst n; exact h

omit [Fintype X] in
theorem Local.diff {Ω : Set X} {F H : Test X m} (h : F.Local Ω) (g : H.Local Ω) :
    (F.diff H).Local Ω := by
  intro j
  exact Sum.rec h g j

omit [Fintype X] in
theorem Local.scale {Ω : Set X} {F : Test X m} (h : F.Local Ω) (x : ℝ) :
    (F.scale x).Local Ω := h

omit [Fintype X] in
theorem Local.follow {Ω : Set X} {F : Test X m} {H : Test X n} (h : F.Local Ω) (g : H.Local Ω) :
    (F.follow H).Local Ω := by
  intro i l p
  induction l using Fin.addCases with
  | left j =>
    simp only [Test.follow,Fin.append_left]
    exact h i.1 j p
  | right j =>
    simp only [Test.follow,Fin.append_right]
    exact g i.2 j p

omit [Fintype X] in
theorem local_one (Ω : Set X) (m : ℕ) : (unit (1 : Schedule X m)).Local Ω := by
  intro i l p
  exact ⟨abs_one,fun _ => rfl⟩

omit [Fintype X] in
theorem local_neg {Ω : Set X} {i : X} (hi : i ∈ Ω) (s : Bool) :
    (short (negative (i,s))).Local Ω := by
  intro j l p
  change |negative (i,s) p| = 1 ∧ _
  unfold short unit
  dsimp only
  unfold negative
  split <;> simp_all

omit [Fintype X] in
theorem local_probe {Ω : Set X} {p : Slot X} (h : p.1 ∈ Ω) (u τ : ℝ) :
    (probe p u τ).Local Ω := by
  have he : (echo p.1 u τ).Local Ω :=
    ((local_neg h false).diff (local_neg h true)).scale _
  have hg : (short (1 : Mask X)).Local Ω := local_one _ _
  unfold probe
  split
  · exact ((he.follow hg).diff (hg.follow he)).scale _
  exact he.follow hg

def sequence (u τ : ℝ) : (w : List (Slot X)) → Test X (2*w.length)
  | [] => unit 1
  | p::w => ((probe p u τ).follow (sequence u τ w)).shift (by simp [mul_add,add_comm])

omit [Fintype X] in
theorem local_sequence {Ω : Set X} {w : List (Slot X)} (h : ∀ p ∈ w, p.1 ∈ Ω) (u τ : ℝ) :
    (sequence u τ w).Local Ω := by
  induction w with
  | nil => exact local_one _ _
  | cons p w ih =>
    rw [sequence]
    exact ((local_probe (h p (by simp)) u τ).follow
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))).shift _

omit [Fintype X] in
theorem sequence_cost (hu : 0 < u) {τ : ℝ} (ht : 0 < τ) (w : List (Slot X)) :
    (sequence u τ w).variation ≤ (4/(τ*u))^w.length * (τ⁻¹)^speed w := by
  induction w with
  | nil => simp [sequence,speed,var_unit]
  | cons p w ih =>
    rw [sequence,var_shift,var_follow]
    have hn (n : ℕ) (F : Test X n) : 0 ≤ F.variation := by unfold variation; positivity
    apply (mul_le_mul (probe_cost u hu ht p) ih (hn ..) (by positivity)).trans
    rw [List.length_cons,pow_succ]
    simp only [speed,List.map_cons,List.sum_cons,pow_add]
    exact le_of_eq (by ring)

theorem sequence_limit (hu : 0 < u) (w : List (Slot X)) :
    Tendsto (fun τ => (sequence u τ w).output G t u e τ) (𝓝[≠] (0:ℝ))
      (𝓝 (value (generators G t u e) w)) := by
  induction w with
  | nil =>
    simp [sequence,out_unit,action,value]
  | cons p w ih =>
    simp only [sequence,out_shift,out_follow,value,List.map_cons,List.prod_cons]
    exact (probe_limit G t u e hu p).mul ih

/-- Actual local sign tests in a common mesh. The two bounds quantify
only the size of the weights. The mesh required for a given accuracy can
depend on the volume. -/
theorem realize (hu : 0 < u) {P : Operator X} {Ω : Set X} {N k : ℕ} {b : ℝ}
    (h : Cost (generators G t u e) Ω P N k b) :
    ∃ F : ℝ → Test X (2*N), (∀ τ, (F τ).Local Ω) ∧
      (∀ τ > 0, (F τ).variation ≤ b * ((4/(τ*u))^N * (τ⁻¹)^k)) ∧
      Tendsto (fun τ => (F τ).output G t u e τ) (𝓝[≠] (0:ℝ)) (𝓝 P) := by
  obtain ⟨I,fi,w,a,hw,ha,rfl⟩ := h
  let R (τ : ℝ) (i : I) : Test X (2*N) :=
    (sequence u τ (w i)).shift (congrArg (2*·) (hw i).1)
  refine ⟨fun τ => blend a (R τ),?_,?_,?_⟩
  · intro τ i
    exact ((local_sequence (hw i.1).2.2 u τ).shift _ i.2)
  · intro τ ht
    rw [var_blend]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simp only [R,var_shift,← (hw i).1,← (hw i).2.1]
    exact sequence_cost u hu ht (w i)
  simp only [out_blend,R,out_shift]
  exact tendsto_finsetSum _ fun i _ => (sequence_limit G t u e hu (w i)).const_smul _

theorem twist_limit (ht : 0 < t) (hu : 0 < u) {Ω : Set X} {i j : X} {d : ℕ}
    (hw : Walk G Ω i j d) :
    ∃ F : ℝ → Test X (2*(4*d+1)), (∀ τ, (F τ).Local Ω) ∧
      (∀ τ > 0, (F τ).variation ≤ (4/t)^(2*d) * ((4/(τ*u))^(4*d+1) * (τ⁻¹)^(2*d))) ∧
      Tendsto (fun τ => (F τ).output G t u e τ) (𝓝[≠] (0:ℝ))
        (𝓝 (act (shiba G (spinOrder X))ᴴ (twist (spinOrder X) i j))) :=
  realize G t u e hu (generate_ring G t u e ht hw)

end Test
end Record
end Hubbard.Electron
