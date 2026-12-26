module

public import Hubbard.ReadCircuit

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {W : Operator (Site L) →L[ℝ] E} {T r e R J : ℝ} {q : ℕ}

variable {δ : ℝ}

variable {a : Bond L} {x₀ y₀ : Site L}

open Set
variable {N : ℕ} {u P : ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] E}
local notation "H₀" => K he ω r e
local notation "Hs" => spinGenerator he ω

variable {v t : ℝ} {f g : ℝ → E}

variable {B₁ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  (Φ : E →L[ℝ] B₁)



omit [CompleteSpace E] in
theorem Opens.post {D : Path L → Operator (Site L)}
    (h : Opens he Z N T r p D) (hf : ∀ A, ‖Φ A‖ ≤ ‖A‖) :
    Opens he (fun z => Φ.comp (Z z)) N T r p D := by
  obtain ⟨g,hh,heq⟩ := h
  refine ⟨fun w z s => Φ (g w z s),?_,?_⟩
  · intro z hz
    refine ⟨fun w hw s hs => (hf _).trans ((hh z hz).bounded w hw s hs),by simp,?_⟩
    intro w hw s hs
    have hd := Φ.hasFDerivAt.comp_hasDerivAt s ((hh z hz).evol w hw s hs)
    simpa only [Function.comp_def,Tree.coupling,map_add,map_zero,map_smul,map_sum] using hd
  intro w z hz
  exact congrArg Φ (heq w z hz)

omit [CompleteSpace E] in
theorem Stage.post (h : Stage he ω Z m N T r e u) (hf : ∀ A, ‖Φ A‖ ≤ ‖A‖) :
    Stage he ω (fun z => Φ.comp (Z z)) m N T r e u := by
  constructor
  · exact fun l hl B hB z hz => (hf _).trans (h.bound l hl B hB z hz)
  · exact fun l hl B hB ha z hz =>
      Φ.hasFDerivAt.comp_hasDerivAt z (h.evolve l hl B hB ha z hz)
  intro l hl B hB p h₁ h₂
  obtain ⟨a,b⟩ := h.openPair l hl B hB p h₁ h₂
  exact ⟨a.post Φ hf,b.post Φ hf⟩



def twin (H : Operator X) (a b s : ℝ) :
    Operator X →L[ℝ] Operator X →L[ℝ] Operator X :=
  ((ContinuousLinearMap.mulLeftRight ℝ (Operator X)).flip (heat H b)).comp (pass H a s)

theorem twin_apply (H A B : Operator X) (a b s : ℝ) :
    twin H a b s A B = heat H (a-s) * A * heat H s * B * heat H b := rfl

theorem twin_deriv (H A B : Operator X) (a b s : ℝ) :
    HasDerivAt (fun z => (twin H a b z).flip B A)
      ((twin H a b s).flip B (bracket H A)) s :=
  ((pass_deriv H A a s).mul_const B).mul_const (heat H b)



open scoped ComplexOrder
variable {s₀ t₀ : ℝ}

theorem two_heat (hk : (H₀).PosSemidef) (ht : 0 ≤ T)
    (hr : |r| * price 24 q ≤ 1/8) (hl : T+t ≤ s₀) (hu : 0 ≤ t₀) :
    TwoSlots he ω Ω t T r e (loss T r q) q (surround H₀ s₀ t₀) (twin H₀ s₀ t₀) := by
  constructor
  · intro A B
    rw [twin_apply,sub_zero,show heat H₀ 0 = 1 from Flow.zero _,mul_one,mul_assoc (heat H₀ s₀)]
    rfl
  intro k B hB
  have hβ := hB.boundary.2.1
  constructor
  · intro s hs l A hA
    have hp : s ∈ Icc 0 s₀ := ⟨hs.1,by linarith [hs.2]⟩
    have ha := (pass_bound hk hp A).trans hA.boundary.2.1
    exact (Bound.mul (Bound.mul ha hβ) (contraction_time hk hu)).trans (by norm_num)
  · intro s hs
    apply Clears.from_right hk ht hr
    intro A
    have hs' : T ≤ s₀-s := by linarith [hs.2]
    rw [backwards_apply,ContinuousLinearMap.flip_apply,twin_apply]
    have hm := contraction_time hk hs.1
    have h₀ := contraction_time hk hu
    have ha : ‖heat H₀ (s₀-s) * Aᴴ‖ ≤ ‖A * heat H₀ T‖ :=
      reverse_cost (heat_adj hk _) (later hk hs' A)
    exact (Bound.mul (Bound.mul (Bound.mul ha hm) hβ) h₀).trans_eq (by ring)
  exact fun s _ _ A _ => twin_deriv H₀ A B s₀ t₀ s


end Charge
end Hubbard.Electron
