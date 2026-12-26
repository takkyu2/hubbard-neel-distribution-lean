module

public import Hubbard.Layer
public import Hubbard.Timed
public import Hubbard.CostFlow

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Signal
open Support Exchange Flip Pieces
variable {S J : Type} [CommGroup S] (F : J → Bank S) {L : ℕ} (he : Even (L+3))
    (Y : Finset (Site L)) (d m : ℕ)

open Circuit
variable [Fintype S] (t u e : ℝ)

def valid (W : Steps (S → Operator (Site L))) : Prop :=
  ∀ p ∈ W, ∃ b, Signal.Admissible F Y d b ∧ p.2 = base t u e he b

def speed (m : ℕ) : ℝ := 8*(rate t u * (m+1))

theorem speed_nonneg : 0 ≤ speed t u m := by unfold speed rate; positivity

variable {t u e F he Y d m} {W : Steps (S → Operator (Site L))}
  {A : S → Operator (Site L)}

omit [Fintype S] in
theorem valid.append {V : Steps (S → Operator (Site L))}
    (h : valid F he Y d t u e W) (g : valid F he Y d t u e V) :
    valid F he Y d t u e (W++V) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h p) (g p)

theorem valid.estimate (h : valid F he Y d t u e W) (ha : Layer F he Y d m 0 A)
    (hz : clock W * speed t u m ≤ 1/2)
    {φ : (S → Operator (Site L)) →L[ℂ] Operator (Site L)}
    {b : ℝ} (hb : 0 ≤ b) (hp : Detection (Atom (fun i => Bank.op _ (F i)) d) φ b 8) :
    ‖φ (push W A)‖ ≤ 2*(b*‖A‖) ∧
    ‖φ (push W A)-φ A‖ ≤ 2*(b*‖A‖)*(clock W*speed t u m) := by
  let M := Layer F he Y d m
  let R := rate t u * (m+1)
  let 𝒮 := {L | Step M L R}
  have hφ : Detection M φ b 8 := fun n X hx => hp n X (Layer.atom hx)
  have hh : Growth 𝒮 φ A (b*‖A‖) (speed t u m) :=
    hφ.growth hb (by norm_num) (fun _ h => h) (by unfold rate; positivity) ha
  have hw : ∀ p ∈ actions W, p.2 ∈ 𝒮 := by
    intro p hp
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    obtain ⟨q,hq,heq⟩ := h l hl
    change Step M (Motion.adjoint l.2) R
    rw [heq]
    exact link_step _ _ _ hq
  rw [← span_actions] at hz ⊢
  exact hh.timed_bound hw (speed_nonneg ..) hz

theorem valid.cost (h : valid F he Y d t u e W) (ha : Layer F he Y d m 0 A)
    (hz : clock W * speed t u m ≤ 1/2) :
    Cost (fun i => Bank.op _ (F i)) d (push W A) (2*‖A‖) := by
  intro φ b hb hp
  exact (h.estimate ha hz hb hp).1.trans_eq (by ring)

theorem valid.difference (h : valid F he Y d t u e W) (ha : Layer F he Y d m 0 A)
    (hz : clock W * speed t u m ≤ 1/2) :
    Cost (fun i => Bank.op _ (F i)) d (push W A - A)
      (2*‖A‖*(clock W * speed t u m)) := by
  intro φ b hb hp
  rw [map_sub]
  exact (h.estimate ha hz hb hp).2.trans_eq (by ring)

end Signal
end Record
end Hubbard.Electron
