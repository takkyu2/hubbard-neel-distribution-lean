module

public import Hubbard.MarkedHeat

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



theorem Feasible.full (h : Feasible he Y τ r β c) (hR : β ≤ R) :
    1 ≤ τ.jump^τ.depth * R := by
  have := zero_le_one.trans h.memory.scale
  refine h.cap.trans (mul_le_mul ?_ hR h.base (pow_nonneg this _))
  rw [Timing.jump,← pow_mul]
  exact pow_le_pow_right₀ h.weight (by omega)

theorem Feasible.unit {Ω' : Finset (Site L)} (h : Feasible he Y τ r β c) (hk : (H₀).PosSemidef)
    (hW : Available ω Ω H₀ τ c k W) (hV : Circuit ω Λ Ω' d V) : ‖W V‖ ≤ 1 := by
  obtain ⟨a,b,Φ,ha,hb,hΦ,_,rfl⟩ := hW
  have hs := contraction_time hk (h.memory.time.trans ((h.wait_le _).trans ha))
  have ht := contraction_time hk (h.memory.time.trans ((h.after_le _).trans hb))
  exact (hΦ (heat H₀ a * V * heat H₀ b)).trans
    ((Bound.mul (Bound.mul hs hV.boundary.2.1) ht).trans (by norm_num))

theorem Feasible.shift (h : Feasible he Y τ r β c)
    (ha : τ.before (k+1) ≤ s₀) (hb : τ.after (k+1) ≤ t₀) (hf : ∀ A, ‖Ψ A‖ ≤ ‖A‖)
    (hh : RecordBound ω Ω H₀ (s₀+t₀) c Ψ) (hv : v ∈ Icc 0 τ.drift) :
    Available ω Ω H₀ τ c k (Ψ.comp (surround H₀ (s₀+v) (t₀-v))) := by
  rw [Timing.before_step] at ha
  rw [Timing.after_step] at hb
  refine ⟨_,_,Ψ,?_,?_,hf,?_,rfl⟩
  · linarith only [ha,hv.1,h.memory.time]
  · linarith only [hb,hv.2]
  rwa [show s₀+v+(t₀-v)=s₀+t₀ by ring]



theorem Feasible.attach (h : Feasible he Y τ r β c) (hk : (H₀).PosSemidef)
    (ha : τ.before (k+1) ≤ s₀) (hb : τ.after k ≤ t₀) (hf : ∀ A, ‖Ψ A‖ ≤ ‖A‖)
    (hh : RecordBound ω Ω H₀ (s₀+(t₀+τ.drift)) c Ψ)
    (hd : Duo ω x₀ y₀ D) (hx : x₀ ∈ Ω) (hy : y₀ ∈ Ω)
    (hv : v ∈ Icc 0 1) (hs : t ∈ Icc 0 2) :
    ∃ W' : Operator (Site L) →L[ℝ] E, Available ω Ω H₀ τ c k W' ∧
    ∀ A, W' A = Ψ (burstSample H₀ D A s₀ (τ.before k) t₀ τ.drift τ.flash v t) := by
  let a := s₀-τ.before k-τ.flash*t
  let B := heat H₀ a * heat (H₀+D) (τ.flash*t)
  have hj := h.short.le
  rw [Timing.before_step] at ha
  have ht := mul_le_mul_of_nonneg_left hs.2 hj
  have h₁ : 0 ≤ a := by dsimp [a];linarith only [ht,h.width,ha]
  have h₂ := mul_nonneg hj hs.1
  have h₃ := mul_nonneg h.rate.slow hv.1
  have h₄ := mul_le_of_le_one_right h.rate.slow hv.2
  have hu : MarkedHeat ω Ω H₀ (a+τ.flash*t) B :=
    (MarkedHeat.free h₁).seq (.field h₂ (Finset.Subset.refl _) (duo_field hd hx hy))
  have hB : ‖B‖ ≤ 1 := (Bound.mul (contraction_time hk h₁)
    (contraction_time (hk.add hd.positive) h₂)).trans (by norm_num)
  let Φ := Ψ.comp (ContinuousLinearMap.mul ℝ _ B)
  refine ⟨Φ.comp (surround H₀ (τ.before k+τ.drift*v) (t₀+τ.drift-τ.drift*v)),
    ⟨_,_,Φ,le_add_of_nonneg_right h₃,?_,?_,hh.prefix hu ?_,rfl⟩,fun A => rfl⟩
  · linarith only [hb,h₄]
  · intro A
    exact (hf (B*A)).trans ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) hB))
  dsimp [a]
  ring


end Charge
end Hubbard.Electron
