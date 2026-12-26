module

public import Hubbard.Samples

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

/-- The statement of the lower half of the comparison, on the physical ground states. -/
def LowerComparison : Prop :=
  ∀ s : ℕ → Sample, Strong s → 3 * gammaLower ≤ liminf (fun n => (s n).Q) atTop

def FullComparison : Prop :=
  ∀ s : ℕ → Sample, Strong s → Comparison weights (fun n => (s n).Q)

def ScalarLimit : Prop :=
  ∀ s : ℕ → Sample, Strong s → Tendsto (fun n => (s n).Q) atTop (𝓝 (R^2))

def LocalLimit : Prop :=
  ∀ s : ℕ → Sample, Strong s → ∃ (f : ℕ → ℕ) (ω : State), Tendsto f atTop atTop ∧
    HeisMin ω ∧ Isotropic ω ∧ ∀ b k, Tendsto (fun n => (s (f n)).W b k) atTop
      (𝓝 (ZWindow.moment ω (XY.Square.square b) k))

def HeisMoments : Prop :=
  ∀ ω, HeisMin ω → Isotropic ω → ∀ k,
    Tendsto (fun b => ZWindow.moment ω (XY.Square.square b) k) atTop (𝓝 (unifMoment R k))

def GlobalMoments : Prop :=
  ∀ s : ℕ → Sample, Strong s → ∀ k, Tendsto (fun n => (s n).M k) atTop (𝓝 (unifMoment R k))

theorem FullComparison.lower (h : FullComparison) : LowerComparison :=
  fun s hs => (h s hs).1

theorem FullComparison.scalar (h : FullComparison) (hw : weights = {R^2 / 3}) : ScalarLimit :=
  fun s hs => squeeze_comparison hw (Eventually.of_forall (fun n => (s n).Q_bound)) (h s hs)

/-- Every escaping reindexing has a sub-reindexing with the stated property. -/
theorem recover_eventual {P : ℕ → Prop}
    (h : ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      ∃ g : ℕ → ℕ, ∀ᶠ n in atTop, P (f (g n))) : ∀ᶠ n in atTop, P n := by
  by_contra hn
  have hf : ∃ᶠ n in atTop, ¬P n := not_eventually.mp hn
  choose f ht hx using frequently_atTop.mp hf
  obtain ⟨g,hg⟩ := h f (tendsto_atTop_mono ht tendsto_id)
  obtain ⟨i,hi⟩ := hg.exists
  exact hx (g i) hi

theorem LocalLimit.upper (h : LocalLimit) (hw : HeisMoments) (s : ℕ → Sample) (hs : Strong s) :
    limsup (fun n => (s n).Q) atTop ≤ R^2 := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  apply limsup_le_of_le (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall (fun n => (s n).Q_bound.1))).isCoboundedUnder_le
  apply recover_eventual
  intro f hf
  obtain ⟨g,ω,_,hm,hi,hb⟩ := h _ (hs.comp hf)
  have ht := (hw ω hm hi 2).const_mul 3
  norm_num [unifMoment] at ht
  have h0 : 3 * (R ^ 2 / 3) = R^2 := by ring
  rw [h0] at ht
  obtain ⟨b,hh⟩ := (ht.eventually (gt_mem_nhds hr)).exists
  refine ⟨g,?_⟩
  filter_upwards [((hb b 2).const_mul 3).eventually (gt_mem_nhds hh)] with n hn
  rw [(s _).Q_eq]
  exact (mul_le_mul_of_nonneg_left ((s _).dominate b) (by norm_num : (0:ℝ) ≤ 3)).trans hn.le

theorem LocalLimit.scalar (h : LocalLimit) (hw : HeisMoments)
    (hg : gammaLower = R^2 / 3) (hl : LowerComparison) : ScalarLimit := by
  intro s hs
  have hh := hl s hs
  rw [hg,show 3*(R^2/3) = R^2 by ring] at hh
  exact tendsto_of_le_liminf_of_limsup_le hh (h.upper hw s hs)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (s n).Q_bound.2))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (s n).Q_bound.1))

theorem LocalLimit.global (h : LocalLimit) (hw : HeisMoments) (hq : ScalarLimit) :
    GlobalMoments := by
  intro s hs k
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply recover_eventual
  intro f hf
  obtain ⟨g,ω,hg,hm,hi,hb⟩ := h _ (hs.comp hf)
  let u := (s ∘ f) ∘ g
  have ht : Strong u := (hs.comp hf).comp hg
  have h2 : Tendsto (fun i => (u i).M 2) atTop (𝓝 (unifMoment R 2)) := by
    norm_num [unifMoment]
    apply ((hq u ht).div_const 3).congr
    intro i
    rw [(u i).Q_eq,mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  have hh := Window.transfer (W:=fun n => (u n).W) (M:=fun n => (u n).M)
    (fun b j => Eventually.of_forall (fun n => (u n).estimate b j)) hb (hw ω hm hi) h2 k
  exact ⟨g,Metric.tendsto_nhds.mp hh ε hε⟩

end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

namespace GlobalMoments

variable (h : GlobalMoments) {s : ℕ → Sample} (hs : Strong s) {a : ℝ × ℝ × ℝ}

include h hs

theorem component (ha : Direction a) (k : ℕ) :
    Tendsto (fun n => (s n).component a k) atTop (𝓝 (unifMoment R k)) :=
  (h s hs k).congr fun n => ((s n).component_eq ha k).symm

theorem pseudo (w : ∀ n, (s n).Attractive) (ha : Direction a) (k : ℕ) :
    Tendsto (fun n => Electron.moment (w n).val ((s n).B a) k) atTop (𝓝 (unifMoment R k)) :=
  (h.component hs ha k).congr fun n =>
    (Electron.Square.pseudo (s n).gs (w n).2 (s n).ht (s n).hu a k).symm

omit h hs in
theorem scaled (k : ℕ) : 2^k * unifMoment R k = unifMoment (2*R) k := by
  simp only [unifMoment,mul_pow]
  split <;> ring

theorem cdw (w : ∀ n, (s n).Attractive) (k : ℕ) :
    Tendsto (fun n => Electron.moment (w n).val (Electron.charge (s n).G (s n).o) k) atTop
      (𝓝 (unifMoment (2*R) k)) := by
  have ht := (h s hs k).const_mul (2^k)
  rw [scaled] at ht
  exact ht.congr fun n => (Electron.Square.cdw (s n).gs (w n).2 (s n).ht (s n).hu k).symm

theorem ratio (hr : 0 < R) :
    Tendsto (fun n => (s n).M 4 / ((s n).M 2)^2) atTop (𝓝 (9/5)) :=
  moment_ratio (M:=fun n => (s n).M) (pow_pos hr 2) (h s hs)

theorem weak (hr : 0 < R) :
    Tendsto (fun n => (s n).μ) atTop (𝓝 (Weak.uniform R hr)) := by
  apply Weak.distribution (ρ:=fun n => born (s n).v (s n).gs.1)
    (v:=fun n => zValue (s n).G) hr radius_bound (fun n σ => zValue_bound _ σ)
  intro k
  exact (h s hs k).congr fun n => zmoment _ _ _ (s n).gs.1 k

theorem measured (hr : 0 < R) (ha : Direction a) {μ : ℕ → ProbabilityMeasure ℝ}
    (hm : ∀ n, Measured (s n).v ((s n).A a) (μ n)) :
    Tendsto μ atTop (𝓝 (Weak.uniform R hr)) :=
  (h.weak hs hr).congr fun n => ((s n).read_component ha).unique (hm n)

theorem measured_pseudo (hr : 0 < R) (w : ∀ n, (s n).Attractive) (ha : Direction a)
    {μ : ℕ → ProbabilityMeasure ℝ}
    (hm : ∀ n, Measured (w n).val ((s n).B a) (μ n)) :
    Tendsto μ atTop (𝓝 (Weak.uniform R hr)) :=
  (h.weak hs hr).congr fun n => ((s n).read_pseudo (w n) ha).unique (hm n)

theorem weak_cdw (hr : 0 < R) :
    Tendsto (fun n => (s n).ν) atTop (𝓝 (Weak.uniform (2*R) (by positivity))) := by
  apply Weak.distribution (ρ:=fun n => born (s n).v (s n).gs.1)
    (v:=fun n σ => 2 * zValue (s n).G σ) (c:=1) _ (by linarith [radius_bound]) ?_
  · intro k
    have ht := (h s hs k).const_mul (2^k)
    rw [scaled] at ht
    apply ht.congr
    intro n
    simp only [mul_pow,Law.mul,Sample.M,zmoment _ _ _ (s n).gs.1]
    rfl
  intro n σ
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [zValue_bound (s n).G σ]

end GlobalMoments
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

theorem strong_nonempty : ∃ s : ℕ → Sample, Strong s := by
  have he (n : ℕ) : Even (2*n+1+3) := by rw [Nat.even_iff]; omega
  choose ψ hψ using fun n => Electron.Square.nonempty (he n) 1 (n+1)
  let s (n : ℕ) : Sample := ⟨2*n+1,he n,1,n+1,one_pos,by positivity,ψ n,hψ n⟩
  exact ⟨s,tendsto_atTop_mono (f:=fun n : ℕ => n) (g:=fun n => 2*n+1) (fun n => by omega)
    tendsto_id, tendsto_one_div_add_atTop_nhds_zero_nat⟩

namespace Sample

variable {Y Z : Type} {l : Filter Y} {m : Filter Z}
  [l.IsCountablyGenerated] [m.IsCountablyGenerated]

structure Grid (s : Y → Z → Sample) (l : Filter Y) (m : Filter Z) : Prop where
  volume : Tendsto (fun p : Y × Z => (s p.1 p.2).L) (l ×ˢ m) atTop
  ratio : Tendsto (fun p : Y × Z => (s p.1 p.2).rate) (l ×ˢ m) (𝓝 0)

variable {s : Y → Z → Sample} {r : ℝ}

theorem Grid.tend (h : Grid s l m) {T : Type} {f : Sample → T} {k : Filter T}
    (hf : ∀ u, Strong u → Tendsto (fun n => f (u n)) atTop k) :
    Tendsto (Function.uncurry (fun y z => f (s y z))) (l ×ˢ m) k := by
  apply tendsto_iff_seq_tendsto.mpr
  intro x hx
  exact hf (fun n => s (x n).1 (x n).2) ⟨h.volume.comp hx,h.ratio.comp hx⟩

def EitherOrder (f : Y → Z → ℝ) (l : Filter Y) (m : Filter Z) (r : ℝ) : Prop :=
  (Tendsto (fun y => liminf (f y) m) l (𝓝 r) ∧ Tendsto (fun y => limsup (f y) m) l (𝓝 r)) ∧
  (Tendsto (fun z => liminf (fun y => f y z) l) m (𝓝 r) ∧
    Tendsto (fun z => limsup (fun y => f y z) l) m (𝓝 r))

variable [l.NeBot] [m.NeBot]

theorem Grid.scalar_orders (h : Grid s l m) (hq : ScalarLimit) :
    EitherOrder (fun y z => (s y z).Q) l m (R^2) :=
  both_orders (h.tend (f:=Sample.Q) hq)

theorem Grid.moment_orders (h : Grid s l m) (hw : GlobalMoments) (k : ℕ) :
    EitherOrder (fun y z => (s y z).M k) l m (unifMoment R k) :=
  both_orders (h.tend (f:=fun a => a.M k) (fun u hu => hw u hu k))

end Sample

theorem ScalarLimit.pair (hq : ScalarLimit) {s : ℕ → Sample} (hs : Strong s)
    (w : ∀ n, (s n).Attractive) :
    Tendsto (fun n => (s n).P (w n)) atTop (𝓝 (2 * R^2 / 3)) := by
  rw [show 2 * R^2 / 3 = 2/3 * R^2 by ring]
  exact ((hq s hs).const_mul (2/3)).congr fun n => ((s n).pair (w n)).symm

end Hubbard
