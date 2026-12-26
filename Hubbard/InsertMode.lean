module

public import Hubbard.LocalModes

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

open ChargeFlow
variable {L : ℕ} (he : Even (L+3))
local notation "Λ" => squareBox he
variable (ω : Ordering (Site L)) (i : Site L)
variable {T r ε b e : ℝ} {q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def K (r e : ℝ) := centered Λ ω r 1 - (e:ℂ) • 1


omit [CompleteSpace E] in
theorem comm_evol (r e b : ℝ) (w : Path L) (W : ℝ → Operator (Site L) →L[ℝ] E)
    (t : ℝ) :
    W t (bracket (K he ω r e) (nested ω Λ i w)) =
    (tree he i b).mode w • W t (nested ω Λ i w) +
      (tree he i b).coupling r (fun v s => W s (nested ω Λ i v)) w t := by
  rw [K,local_generator,
    show (depth w:ℂ)/2 = (((depth w:ℝ)/2:ℝ):ℂ) by push_cast;rfl,
    Complex.coe_smul,Complex.coe_smul,map_sub,map_smul,map_smul,map_sum,
    Tree.coupling,child_sum,neg_smul,sub_eq_add_neg]
  rfl

structure Insertion (W : ℝ → Operator (Site L) →L[ℝ] E) (g : Path L → ℝ → E)
    (T r e ε b : ℝ) (q : ℕ) : Prop where
  bounded : ∀ w : Path L, w.length ≤ q → ∀ t ∈ Set.Icc 0 T,
    ‖W t (nested ω Λ i w)‖ ≤ |b| ^ w.length
  source : ∀ w : Path L, w.length < q → ∀ t ∈ Set.Icc 0 T, ‖g w t‖ ≤ |b| ^ w.length * ε
  evol : ∀ w : Path L, w.length < q → ∀ t ∈ Set.Icc 0 T,
    HasDerivAt (fun s => W s (nested ω Λ i w))
      (W t (bracket (K he ω r e) (nested ω Λ i w)) + g w t) t

variable {he ω i} {W : ℝ → Operator (Site L) →L[ℝ] E} {g : Path L → ℝ → E}

theorem Insertion.replace (h : Insertion he ω i W g T r e ε b q)
    (ht : 0 ≤ T) (hε : 0 ≤ ε) (hr : |r| * price b q ≤ 1/8) :
    ‖W T (lower ω i - correction he ω i T r q)‖ ≤
      Real.exp (-T/4) + Tree.err (price b q) r ε q := by
  let f (w : Path L) (t : ℝ) := W t (nested ω Λ i w)
  have hD : (tree he i b).Runs T r ε q f g := by
    refine ⟨h.bounded,h.source,?_⟩
    intro w hw t hs
    have hh := h.evol w hw t hs
    rw [comm_evol he ω i r e b,add_assoc] at hh
    exact hh
  have h' := hD.replace (tree_cost he i b q) (price_nonneg ..) hε hr ht
    (i:=[]) rfl (W T) (nested ω Λ i) (fun _ _ => rfl)
  rw [predict_base] at h'
  rw [map_sub]
  simpa only [tree,List.length_nil,pow_zero,one_mul,f,nested,correction] using h'

end Charge
end Hubbard.Electron
