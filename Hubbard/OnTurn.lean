module

public import Hubbard.Deform

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {ι : Type} {s E T : Finset ι} {i : ι} {d K : ℕ}
  {A B P Q ρ : ℝ} {F H : (ι → ℂ) → ℂ}
variable {c ε σ θ : ℝ} {D G : Type} [AddMonoid G] {χ : G → D → ℂ} {w : G → ℝ}

def capLevel (c : ℝ) := 1 - c/128
def freeCost (ε : ℝ) := total ε * 4

structure Working (c ε σ ρ : ℝ) : Prop where
  pos : 0 < c
  small : c ≤ 1
  rates : Rates (capLevel c) (1-c/256) (c/128) ε σ ρ
  room : capLevel c ≤ ρ

theorem working (hc : 0 < c) (hc' : c ≤ 1) : ∃ ε σ ρ, Working c ε σ ρ := by
  have hm : 0 < capLevel c := by unfold capLevel;linarith
  have hm' : capLevel c < 1-c/256 := by unfold capLevel;linarith
  obtain ⟨ε,σ,ρ,h⟩ := rates (by positivity : 0 < c/128) (by linarith) hm hm' (by linarith)
  refine ⟨ε,σ,max ρ (capLevel c),hc,hc',?_,le_max_right _ _⟩
  refine ⟨h.pos,h.weak,h.shrink,h.speed.trans_le (le_max_left _ _),
    max_lt h.slow (by linarith),h.inside,h.outer,h.extend,?_⟩
  intro f hf hM j
  exact (h.powers hf hM j).mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h.speed.le (le_max_left _ _) _)
    (zero_le_one.trans (total_ge h.weak)))

theorem Working.free (h : Working c ε σ ρ) : 2 ≤ freeCost ε := by
  unfold freeCost
  linarith [total_ge h.rates.pos]

def Fits (K : ℕ) (c : ℝ) (s : ι → ℂ) : Prop :=
  ∃ E : Finset ι, E.card ≤ K ∧ ∀ i ∉ E, Close c (s i)

def line (c : ℝ) (s : ι → ℂ) (ζ : ℂ) (i : ι) := raw (s i) + ζ * move c (s i)

@[simp] theorem line_zero (c : ℝ) (s : ι → ℂ) : line c s 0 = fun i => raw (s i) := by
  funext i
  simp [line]

theorem Fits.admissible {s : ι → ℂ} (ha : Fits K c s)
    (hs : ∀ i, Modest (s i)) (θ : ℝ) :
    Admissible K (capLevel c) (c/128) (offset c θ) (slope θ) (fun i => realInput θ (s i)) := by
  obtain ⟨E,hk,hh⟩ := ha
  exact ⟨E,hk,fun i hi => safe_interior (hs i) (hh i hi) θ⟩

theorem Robust.raw_bound (hf : Robust K (total σ) (freeCost ε) ρ F R)
    (h : Working c ε σ ρ) {s : ι → ℂ} (hs : ∀ i, Modest (s i))
    (ha : Fits K c s) : ‖F (fun i => raw (s i))‖ ≤ R := by
  obtain ⟨E,hk,hh⟩ := ha
  exact hf.eval (total_ge h.rates.weak) hk
    (fun i hi => ((hh i hi).raw (hs i)).trans h.room)
    (fun i _ => (hs i).raw.trans h.free)

variable [Fintype ι] {S : D → ι → ℂ}

def massFactor (ι : Type) [Fintype ι] (K : ℕ) (R : ℝ) :=
  overhead (univ : Finset ι) K * R

theorem massFactor_nn (ι : Type) [Fintype ι] (K : ℕ) (h : 0 ≤ R) : 0 ≤ massFactor ι K R := by
  unfold massFactor overhead
  positivity

theorem Robust.on_turn (hf : Robust K (total σ) (freeCost ε) ρ F R)
    (h : Working c ε σ ρ) (hR : 0 ≤ R) (hl : Law χ w)
    (hs : ∀ t i, Modest (S t i))
    (hu : ∀ i, Carrier χ w σ (fun t => realInput θ (S t i))) :
    ∃ g, Wiener χ w g (massFactor ι K R) ∧
      ∀ t, Fits K c (S t) → g t = F (line c (S t) (turn θ)) := by
  have hg := Robust.transport (F:=F) (K:=K) (u:=fun i t => realInput θ (S t i))
    h.rates hl hf hR hu (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 4)
    (fun i t => free_interior h.pos.le h.small (hs t i) θ)
  obtain ⟨g,hg,he⟩ := hg
  refine ⟨g,hg,fun t ht => (he t (ht.admissible (hs t) θ)).trans ?_⟩
  apply congrArg F
  funext i
  exact (deform c θ (S t i)).symm

end Hubbard.Trig
