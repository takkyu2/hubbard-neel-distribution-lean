module

public import Hubbard.PositivePowers

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {ι : Type} {s E T : Finset ι} {i : ι} {d K : ℕ}
  {A B P Q ρ : ℝ} {F H : (ι → ℂ) → ℂ}
variable {a u e : ℝ}
variable [DecidableEq ι]
variable {L : ℕ → Finset ι} {r j h : ℕ}
variable {D : Type} {F : ℂ → D → ι → ℂ} {f : ℂ → D → ℂ}

namespace PositivePowers

theorem series (hf : PositivePowers f) (d : ℕ) :
    PositivePowers (fun z t => seriesPoly d (f z t)) :=
  sum (range d) (f:=fun l z t => f z t ^ l) fun l _ => hf.pow l

theorem marks (hF : ∀ i, PositivePowers (fun z t => F z t i))
    (d : ℕ) (s T : Finset ι) : PositivePowers (fun z t => mark d s T (F z t)) := by
  apply prod s (f:=fun i z t => if i ∈ T then seriesPoly d (F z t i) else 1 - F z t i ^ d)
  intro i _
  by_cases hi : i ∈ T
  · simpa only [hi,↓reduceIte] using (hF i).series d
  simpa only [hi,↓reduceIte] using (const (fun _ => 1)).sub ((hF i).pow d)

theorem skips (hF : ∀ i, PositivePowers (fun z t => F z t i))
    (d r : ℕ) (L : ℕ → Finset ι) : PositivePowers (fun z t => skipped d L r (F z t)) :=
  prod (range r) (f:=fun j z t => 1 - mark d (L j) ∅ (F z t))
    fun _ _ => (const (fun _ => 1)).sub (marks hF _ _ _)

theorem tickets (hF : ∀ i, PositivePowers (fun z t => F z t i))
    (d r h : ℕ) (L : ℕ → Finset ι) (j : ℕ) (T : Finset ι) :
    PositivePowers (fun z t => ticket d r h L j T (F z t)) :=
  ((skips hF d r L).series h).mul ((marks hF d (L j) T).mul (skips hF d j L))

theorem affine (b f : D → ℂ) :
    PositivePowers (fun z t => b t + z * f t) :=
  (const b).add (param.mul (const f))

end PositivePowers

namespace PositivePowers

theorem oscillation {b c : D → ι → ℂ} (d r h : ℕ) (L : ℕ → Finset ι) (j : ℕ) (T : Finset ι) :
    PositivePowers (fun ζ t => ticket d r h L j T (fun i => b t i + ζ * c t i)) :=
  tickets (F:=fun ζ t i => b t i + ζ * c t i)
    (fun i => affine (fun t => b t i) (fun t => c t i)) d r h L j T

theorem weighted {κ : Type} [DecidableEq κ] {b c : D → ι → ℂ} {p q : D → κ → ℂ}
    (d r h : ℕ) (L : ℕ → Finset ι) (j : ℕ) (T : Finset ι)
    (d' r' h' : ℕ) (L' : ℕ → Finset κ) (j' : ℕ) (T' : Finset κ)
    (x y : D → ℂ) :
    PositivePowers (fun ζ t => (x t + ζ * y t) *
      ticket d r h L j T (fun i => b t i + ζ * c t i) *
      ticket d' r' h' L' j' T' (fun i => p t i + ζ * q t i)) :=
  ((affine x y).mul (oscillation (b:=b) (c:=c) d r h L j T)).mul
    (oscillation (b:=p) (c:=q) d' r' h' L' j' T')

end PositivePowers

end Hubbard.Trig
