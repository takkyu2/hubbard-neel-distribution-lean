module

public import Hubbard.VectorMean

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}
variable {ι : Type} {I J : Finset ι} {f g : ι → Vector} {w₀ w₁ : ι → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]



theorem blend_split (I : Finset ι) (w : ι → ℝ) (m : ℝ) (f : ι → E) :
    blend I w f = blend I (fun i => w i-m) f + m • mean I f := by
  simp only [blend,sub_smul,mean_sub,mean_mul,sub_add_cancel]

/-- Subtracting a uniform floor makes the constant part of the
weights pay only the centering error. -/
theorem floor_gain {f : ι → E} {A : E} (hi : I.Nonempty) (hm : 0 ≤ m)
    (hw : ∀ i ∈ I, m ≤ w₀ i) (hf : ∀ i ∈ I, ‖f i-A‖ ≤ σ)
    (hc : ‖mean I f - A‖ ≤ δ) :
    ‖blend I w₀ f - mean I w₀ • A‖ ≤ (mean I w₀-m)*σ + m*δ := by
  rw [← blend_repr,blend_split I w₀ m (fun i => f i-A)]
  apply (norm_add_le ..).trans
  apply add_le_add
  · have h : ∀ i ∈ I, 0 ≤ w₀ i-m := fun i hi => sub_nonneg.mpr (hw i hi)
    have hh := blend_norm (f:=fun i => f i-A) h hf
    rw [mean_center hi] at hh
    exact hh
  rw [mean_center hi,norm_smul,Real.norm_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left hc hm

omit [NormedSpace ℝ E] in
theorem two_norm {u v w : E} (hu : ‖u-v‖ ≤ b) (hv : ‖v-w‖ ≤ c) : ‖u-w‖ ≤ b+c :=
  (norm_sub_le_norm_sub_add_norm_sub u v w).trans (add_le_add hu hv)

omit [NormedSpace ℝ E] in
theorem ball_pair {u v w : E} (hu : ‖u-w‖ ≤ b) (hv : ‖v-w‖ ≤ c) : ‖u-v‖ ≤ b+c :=
  two_norm hu ((norm_sub_rev ..).le.trans hv)

theorem blend_close (hw : ∀ i ∈ I, 0 ≤ w₀ i) (h : ∀ i ∈ I, ‖f i-a‖ ≤ b) :
    ‖blend I w₀ f - mean I w₀ • a‖ ≤ mean I w₀*b := by
  rw [← blend_repr]
  exact blend_norm hw h



theorem dir_scale (hx : 0 < x) (hu : Direction u) : dir (x • u) = u := by
  rw [dir,mag_smul,mag_unit hu,abs_of_pos hx,mul_one,inv_smul_smul₀ hx.ne']

theorem mag_from (hu : Direction u) (hx : 0 ≤ x) (he : ‖v-x • u‖ ≤ δ) :
    x-2*δ ≤ mag v := by
  have h := mag_lip v (x • u)
  rw [mag_smul,mag_unit hu,abs_of_nonneg hx,mul_one] at h
  linarith only [(abs_le.mp h).1,he]

theorem dir_from (hu : Direction u) (hm : 0 < m) (hx : m ≤ x)
    (he : ‖v-x • u‖ ≤ δ) : ‖dir v-u‖ ≤ 3/m*δ := by
  have hx' := hm.trans_le hx
  have h₀ : m ≤ mag (x • u) := by rw [mag_smul,mag_unit hu,abs_of_pos hx',mul_one];exact hx
  have h := dir_lip hm h₀ v
  rw [dir_scale hx' hu,norm_sub_rev _ v] at h
  rw [norm_sub_rev]
  exact h.trans (mul_le_mul_of_nonneg_left he (by positivity))



/-- A reference cap on which the two transverse coordinates
track all of the small-window directions. -/
structure Cluster (I : Finset ι) (p : Plane) (a : Vector) (f : ι → Vector)
    (h σ : ℝ) : Prop where
  live : I.Nonempty
  unit : ∀ i ∈ I, Direction (f i)
  cap : ∀ i ∈ I, ‖f i-p.a‖ ≤ h
  tight : ∀ i ∈ I, ‖lift p (f i)-a‖ ≤ σ

theorem Cluster.diam (h₀ : Cluster I p a f h σ) (hh : h ≤ 1/510) {i j : ι}
    (hi : i ∈ I) (hj : j ∈ I) : ‖f i-f j‖ ≤ 4*σ := by
  have hl := ball_pair (h₀.tight i hi) (h₀.tight j hj)
  linarith only [hl,lift_inverse hh (h₀.unit i hi) (h₀.unit j hj)
    (h₀.cap i hi) (h₀.cap j hj)]

theorem Cluster.bound (h₀ : Cluster I p a f h σ) (hh : h ≤ 1/510)
    (hn : ∀ i ∈ I, 0 ≤ w₀ i) (hw : mean I w₀ ≤ 4)
    (he : ‖u-blend I w₀ f‖ ≤ δ) (hδ : δ ≤ σ) {i : ι} (hi : i ∈ I) :
    ‖u-mean I w₀ • f i‖ ≤ 17*σ := by
  have hs := (norm_nonneg _).trans (h₀.tight i hi)
  have hl := blend_close (a:=f i) hn (fun j hj => h₀.diam hh hj hi)
  exact (two_norm he hl).trans (by linarith only [hδ,mul_le_mul_of_nonneg_right hw hs])



theorem Cluster.rough (h₀ : Cluster I p a f h σ) (hh : h ≤ 1/510)
    (hm : 0 < m) (hn : ∀ i ∈ I, m ≤ w₀ i) (hw : mean I w₀ ≤ 4)
    (he : ‖u-blend I w₀ f‖ ≤ δ) (hδ : δ ≤ σ) :
    mean I w₀-34*σ ≤ mag u ∧
    ∀ i ∈ I, ‖dir u-f i‖ ≤ 51*σ/m := by
  have ht := mean_lower h₀.live hn
  have hb i (hi : i ∈ I) :=
    h₀.bound hh (fun j hj => hm.le.trans (hn j hj)) hw he hδ hi
  constructor
  · obtain ⟨i,hi⟩ := h₀.live
    linarith only [mag_from (h₀.unit i hi) (hm.le.trans ht) (hb i hi)]
  intro i hi
  exact (dir_from (h₀.unit i hi) hm ht (hb i hi)).trans_eq (by ring)


end Hubbard.Compass
