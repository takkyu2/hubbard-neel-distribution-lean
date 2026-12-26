module

public import Hubbard.ChannelBasis

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open Electron Electron.Record
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {A B C E : Channel M} {H K : Operator M}

def Incr (o : Order M) (H K : Operator M) :=
  Coupled o H K H K ∧ Coupled o H H K K

variable {o} {L P : Operator M}

theorem incr_of_families {F G : ℝ → Channel M} (h : Slice o F H) (k : Slice o G K)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), Rising o (F x) (G x)) : Incr o H K :=
  ⟨⟨_,_,_,_,h,k,h,k,he.mono (fun _ hx => hx.horiz)⟩,
   ⟨_,_,_,_,h,h,k,k,he.mono (fun _ hx => hx.vert)⟩⟩

theorem Incr.add (u : Incr o H K) (v : Incr o L P) : Incr o (H+L) (K+P) :=
  ⟨u.1.add v.1,u.2.add v.2⟩

theorem Incr.sum {ι : Type} (s : Finset ι) (a b : ι → Operator M)
    (h : ∀ i ∈ s, Incr o (a i) (b i)) :
    Incr o (∑ i ∈ s, a i) (∑ i ∈ s, b i) :=
  ⟨Coupled.sum s a b a b (fun i hi => (h i hi).1),
    Coupled.sum s a a b b (fun i hi => (h i hi).2)⟩

theorem Incr.start (u : Incr o H K) : Approx o H := u.1.fst

theorem Incr.finish (u : Incr o H K) : Approx o K := by
  obtain ⟨_,_,_,_,_,k,_⟩ := u.1
  exact ⟨_,k⟩

variable (o)

theorem incr_up (i : M) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Incr o ((a:ℂ) • cp (c o i true)) ((b:ℂ) • cp (c o i true)) := by
  refine incr_of_families (slice_increment o _ ha (fun _ hx => good_up o i hx))
    (slice_increment o _ (ha.trans hab) (fun _ hx => good_up o i hx)) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  exact up_rising o i (mul_nonneg hx.le ha) (mul_le_mul_of_nonneg_left hab hx.le)

theorem incr_down (i : M) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Incr o ((b:ℂ) • cp (c o i false)) ((a:ℂ) • cp (c o i false)) := by
  refine incr_of_families (slice_increment o _ (ha.trans hab) (fun _ hx => good_down o i hx))
    (slice_increment o _ ha (fun _ hx => good_down o i hx)) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  exact down_rising o i (mul_nonneg hx.le ha) (mul_le_mul_of_nonneg_left hab hx.le)

def drive (f : M → ℝ) (x y : ℝ) :=
  ∑ i, (((x*f i : ℝ) : ℂ) • cp (c o i true) + ((y*f i : ℝ) : ℂ) • cp (c o i false))

theorem incr_drive {f : M → ℝ} (hf : ∀ i, 0 ≤ f i) {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    Incr o (drive o f a d) (drive o f b c) := by
  apply Incr.sum
  intro i _
  exact (incr_up o i (mul_nonneg ha (hf i)) (mul_le_mul_of_nonneg_right hab (hf i))).add
    (incr_down o i (mul_nonneg hc (hf i)) (mul_le_mul_of_nonneg_right hcd (hf i)))

variable {o} {H₀ : Operator M} {t : ℝ}

theorem Incr.mixed (h : Approx o H₀) (x : Incr o H K) (y : Incr o L P) (ht : 0 < t) :
    logZ (H₀+H+L) t + logZ (H₀+K+P) t ≤
      logZ (H₀+K+L) t + logZ (H₀+H+P) t :=
  ((h.const.add x.1).add y.2).submodular ht

theorem mixed_piece (h : Approx o H₀) (x : Incr o H K)
    {A B : Operator M} (y : Incr o L A) (y' : Incr o A P)
    (z : Incr o L B) (z' : Incr o B P) (ht : 0 < t) :
    |logZ (H₀+K+B) t - logZ (H₀+K+A) t - (logZ (H₀+H+B) t - logZ (H₀+H+A) t)| ≤
    logZ (H₀+K+L) t + logZ (H₀+H+P) t - logZ (H₀+H+L) t - logZ (H₀+K+P) t := by
  rw [abs_le]
  constructor
  · linarith only [x.mixed h y ht,x.mixed h z' ht]
  · linarith only [x.mixed h z ht,x.mixed h y' ht]

theorem mixed_block (h : Approx o H₀) {A B C D : Operator M}
    (x : Incr o H A) (x' : Incr o A K) (u : Incr o H B) (u' : Incr o B K)
    (y : Incr o L C) (y' : Incr o C P) (v : Incr o L D) (v' : Incr o D P)
    (w : Incr o L P) (ht : 0 < t) :
    |logZ (H₀+B+D) t - logZ (H₀+B+C) t - logZ (H₀+A+D) t + logZ (H₀+A+C) t| ≤
    2 * (logZ (H₀+K+L) t + logZ (H₀+H+P) t - logZ (H₀+H+L) t - logZ (H₀+K+P) t) := by
  have h₁ := abs_le.mp (mixed_piece h x y y' v v' ht)
  have h₂ := abs_le.mp (mixed_piece h u y y' v v' ht)
  rw [abs_le]
  constructor
  · linarith only [h₁.2,h₂.1,x'.mixed h w ht,u'.mixed h w ht]
  · linarith only [h₁.1,h₂.2,x'.mixed h w ht,u'.mixed h w ht]

def rectangle (o : Order M) (H₀ : Operator M) (f g : M → ℝ) (a b c d : ℝ) :=
  H₀ + drive o f a b + drive o g c d

theorem mixed_rectangle (h : Approx o H₀) {f g : M → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t) :
    |logZ (rectangle o H₀ f g b b b b) t - logZ (rectangle o H₀ f g b b a a) t -
      logZ (rectangle o H₀ f g a a b b) t + logZ (rectangle o H₀ f g a a a a) t| ≤
    2 * (logZ (rectangle o H₀ f g b a a b) t + logZ (rectangle o H₀ f g a b b a) t -
      logZ (rectangle o H₀ f g a b a b) t - logZ (rectangle o H₀ f g b a b a) t) :=
  mixed_block h
    (incr_drive o hf ha le_rfl ha hab) (incr_drive o hf ha hab ha le_rfl)
    (incr_drive o hf ha hab (ha.trans hab) le_rfl) (incr_drive o hf (ha.trans hab) le_rfl ha hab)
    (incr_drive o hg ha le_rfl ha hab) (incr_drive o hg ha hab ha le_rfl)
    (incr_drive o hg ha hab (ha.trans hab) le_rfl) (incr_drive o hg (ha.trans hab) le_rfl ha hab)
    (incr_drive o hg ha hab ha hab) ht

end Transverse
end Hubbard
