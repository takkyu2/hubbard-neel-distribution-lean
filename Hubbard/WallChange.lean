module

public import Hubbard.MixedSource

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open Electron Electron.Record Electron.Charge Electron.Exchange
open scoped ComplexOrder Matrix.Norms.L2Operator
local notation "ω" => spinOrder M
variable (Λ : Electron.Lattice M) {i j k : M} {F G : Operator M} {r u : ℝ}

variable {K : Edge M → Bool → ℝ} {v a : M → ℝ} {ψ : Ket M} {p B : ℝ}

variable {Λ} {w f g s : M → ℝ} {d : ℝ}

def Pins (r u d : ℝ) (v w f : M → ℝ) :=
  ∀ i, v i ≠ w i → 0 < f i ∧ 2*(|v i| + 4096*(r^2/u)) ≤ f i*d^2

omit [Fintype M] in
theorem Pins.enlarge (h : Pins r u d v w f) (hg : ∀ i, 0 ≤ g i) :
    Pins r u d v w (f+g) := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := h i hi
  have hx : f i ≤ (f+g) i := le_add_of_nonneg_right (hg i)
  exact ⟨h₁.trans_le hx,h₂.trans (mul_le_mul_of_nonneg_right hx (sq_nonneg _))⟩

theorem pinned_change_le (hΛ : Four Λ) (hr : 0 ≤ r) (hu : 0 < u) (hd : 0 ≤ d)
    (hf : Pins r u d v w f) :
    uniformP Λ r u v f ≤ uniformP Λ r u w f + d * ∑ i, |v i - w i| := by
  have hp := network_peak Λ u (fun _ _ => r) v f
  apply hp.compare (network_peak ..)
  intro ψ hn he
  rw [network_field_diff,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [sub_self,zero_mul,add_zero]
  by_cases hi : v i = w i
  · simp [hi]
  obtain ⟨hx,hy⟩ := hf i hi
  have hK : ∀ (_ : Edge M) (_ : Bool), |r| ≤ 2*r :=
    fun _ _ => by rw [abs_of_nonneg hr];linarith
  have hz := pinned_Z hΛ hu hK hp hn he i hx.le
  have ht : |(ev ψ (Zsite i)).re| ≤ d :=
    abs_le_of_sq_le_sq (le_of_mul_le_mul_left (hz.trans hy) hx) hd
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_comm d]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

theorem pinned_change (hΛ : Four Λ) (hr : 0 ≤ r) (hu : 0 < u) (hd : 0 ≤ d)
    (hf : Pins r u d v w f) (hg : Pins r u d w v f) :
    |uniformP Λ r u v f - uniformP Λ r u w f| ≤ d * ∑ i, |v i - w i| := by
  have h := pinned_change_le hΛ hr hu hd hg
  simp only [abs_sub_comm (w _) (v _)] at h
  rw [abs_le]
  constructor <;> linarith only [pinned_change_le hΛ hr hu hd hf,h]

def variation (Λ : Electron.Lattice M) (r u : ℝ) (v w a : M → ℝ) :=
  uniformP Λ r u v a - uniformP Λ r u w a

def wallError (Λ : Electron.Lattice M) (r u : ℝ) (v w f g s : M → ℝ) (B d : ℝ) (N : ℕ) :=
  8*(N:ℝ)^2*(B + 1088*(r^2/u))*dirichlet Λ s +
    4*gap N*((∑ i, f i)+(∑ i, g i)) + 2*d*(∑ i, |v i - w i|)

theorem wall_change (hΛ : Four Λ) (hr : 0 ≤ r) (hu : 0 < u) (hs : Smooth Λ s)
    (hB : 0 ≤ B) (hv : ∀ e : Edge M, s e.1 ≠ s (tip Λ e) → |v e.1| ≤ B)
    (hw : ∀ e : Edge M, s e.1 ≠ s (tip Λ e) → |w e.1| ≤ B)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hx : ∀ i, f i ≠ 0 → s i = 1/2) (hy : ∀ i, g i ≠ 0 → s i = -(1/2))
    (hd : 0 ≤ d) (hp : Pins r u d v w f) (hq : Pins r u d w v f) (N : ℕ) :
    |variation Λ r u v w g - variation Λ r u v w 0| ≤ wallError Λ r u v w f g s B d N := by
  have hm := mixed_source hΛ hr hu hs hB hv hf hg hx hy N
  have hn := mixed_source hΛ hr hu hs hB hw hf hg hx hy N
  have h₁ := pinned_change hΛ hr hu hd hp hq
  have h₂ := pinned_change hΛ hr hu hd (hp.enlarge hg) (hq.enlarge hg)
  unfold variation wallError
  rw [abs_le] at hm hn h₁ h₂ ⊢
  constructor <;> linarith only [hm.1,hm.2,hn.1,hn.2,h₁.1,h₁.2,h₂.1,h₂.2]

end Transverse
end Hubbard
