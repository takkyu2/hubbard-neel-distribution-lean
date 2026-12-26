module

public import Hubbard.ReadTiming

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

open ChargeFlow Support
variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {Y Ω : Finset (Site L)} {V : Operator (Site L)} {p : Site L}
local notation "Λ" => squareBox he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Operator (Site L) →L[ℝ] E} {T r e R J : ℝ} {q : ℕ}

variable {δ : ℝ}

variable {a : Bond L} {x₀ y₀ : Site L}

open Set
variable {N : ℕ} {u P : ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] E}
local notation "H₀" => K he ω r e
local notation "Hs" => spinGenerator he ω

variable {v t : ℝ} {f g : ℝ → E}

variable {U : Operator (Site L)} {l j₀ : ℕ}
  {F : ℝ → Operator (Site L) →L[ℝ] Operator (Site L) →L[ℝ] E}

open scoped ComplexOrder
variable {s₀ t₀ : ℝ}
  {Ψ : Operator (Site L) →L[ℝ] E}

variable {ξ : ℝ} {D : Operator (Site L)}

variable {M : ℕ}

variable {Gm : ℝ → Operator (Site L)}

variable {α β : ℝ} {k : ℕ}
  {Live : ℕ → (Operator (Site L) →L[ℝ] E) → Prop}

variable {τ : Timing}



/-- A product of heat intervals. The extra potential in each interval
multiplies the corresponding occupation mark by a number of modulus ≤ 1. -/
inductive MarkedHeat (o : Ordering X) (S : Finset X) (H : Operator X) : ℝ → Operator X → Prop
 | free {s : ℝ} (hs : 0 ≤ s) : MarkedHeat o S H s (heat H s)
 | field {s : ℝ} (hs : 0 ≤ s) {D : Operator X} {F : Finset X}
    (hF : F ⊆ S) (h : Mask.Admissible o F D) :
    MarkedHeat o S H s (heat (H+D) s)
 | seq {s t : ℝ} {A B : Operator X} (hA : MarkedHeat o S H s A) (hB : MarkedHeat o S H t B) :
    MarkedHeat o S H (s+t) (A*B)

def RecordBound (o : Ordering X) (S : Finset X) (H : Operator X) (t c : ℝ)
    (Ψ : Operator X →L[ℝ] E) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ A, MarkedHeat o S H t A → ‖Ψ (z • A)‖ ≤ c

theorem RecordBound.prefix {H : Operator X} {Φ : Operator X →L[ℝ] E}
    (h : RecordBound o S H t c Φ)
    (hA : MarkedHeat o S H v A) (heq : v+u=t) :
    RecordBound o S H u c (Φ.comp (ContinuousLinearMap.mul ℝ _ A)) := by
  intro z hz B hB
  have hh := hA.seq hB
  rw [heq] at hh
  change ‖Φ (A * z • B)‖ ≤ _
  rw [Matrix.mul_smul]
  exact h z hz _ hh

theorem RecordBound.tilted {z : ℂ} (h : RecordBound ω Ω H₀ (s₀+t₀) c Ψ)
    (hz : ‖z‖ ≤ 1) (hs : 0 ≤ s₀) (hv : v ∈ Icc 0 t₀)
    (hy : Y ⊆ Ω) (hD : Mask.Admissible ω Y D) :
    ‖Ψ (Charge.tilted H₀ D s₀ t₀ v (z • 1))‖ ≤ c := by
  have hh : MarkedHeat ω Ω H₀ (s₀+v+(t₀-v))
      (heat H₀ s₀ * heat (H₀+D) v * heat H₀ (t₀-v)) :=
    ((MarkedHeat.free hs).seq (.field hv.1 hy hD)).seq (.free (sub_nonneg.mpr hv.2))
  rw [show s₀+v+(t₀-v)=s₀+t₀ by ring] at hh
  rw [tilted_apply,Matrix.mul_smul,mul_one,Matrix.smul_mul]
  exact h z hz _ hh



def Available (ω : Ordering (Site L)) (Ω : Finset (Site L)) (H : Operator (Site L))
    (τ : Timing) (c : ℝ) (k : ℕ) (W : Operator (Site L) →L[ℝ] E) :=
  ∃ (a b : ℝ) (Φ : Operator (Site L) →L[ℝ] E),
    τ.before k ≤ a ∧ τ.after k ≤ b ∧ (∀ A, ‖Φ A‖ ≤ ‖A‖) ∧
    RecordBound ω Ω H (a+b) c Φ ∧ W = Φ.comp (surround H a b)

theorem Feasible.wait_le (h : Feasible he Y τ r β c) (k : ℕ) :
    τ.wait ≤ τ.before k := by
  rw [Timing.before]
  exact le_mul_of_one_le_left h.memory.time (by simp)

theorem Feasible.after_le (h : Feasible he Y τ r β c) (k : ℕ) :
    τ.wait ≤ τ.after k :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.rate.slow)

theorem Feasible.end_time (h : Feasible he Y τ r β c) (hk : k+1 ≤ 3*τ.depth) :
    τ.before k ∈ Icc 0 (τ.before (3*τ.depth)) := by
  refine ⟨h.memory.time.trans (h.wait_le _),?_⟩
  unfold Timing.before
  exact mul_le_mul_of_nonneg_right (by gcongr;omega) h.memory.time

theorem Feasible.drop (h : Feasible he Y τ r β c)
    (hW : Available ω Ω H₀ τ c (k+1) W) : Available ω Ω H₀ τ c k W := by
  obtain ⟨a,b,Φ,ha,hb,hΦ,hh,hW⟩ := hW
  rw [Timing.before_step] at ha
  rw [Timing.after_step] at hb
  exact ⟨a,b,Φ,(le_add_of_nonneg_left h.memory.time).trans ha,
    (le_add_of_nonneg_right h.rate.slow).trans hb,hΦ,hh,hW⟩


end Charge
end Hubbard.Electron
