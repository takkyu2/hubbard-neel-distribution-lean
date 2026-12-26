module

public import Hubbard.Fields

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard

open Window Finset

namespace Window

variable {Ω G I J : Type} [Fintype G] [AddCommGroup G]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

variable (ρ : Law Ω) (v : Ω → G → ℝ) (u : I → G) (w : J → G)


def blend (u : I → G) (w : J → G) (z : I × J) := u z.1 + w z.2

omit [Fintype G] in
theorem block_blend (a : G → ℝ) (x : G) :
    block a (blend u w) x = block (block a w) u x := by
  simp only [block,avg_eq,blend,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    ← sum_div,add_assoc]
  ring

omit [Fintype G] in
theorem block_abel (a : G → ℝ) (x : G) :
    block a (blend u w) x = block a (blend w u) x := by
  simp only [block,avg_eq,blend,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  rw [sum_comm,mul_comm]
  simp_rw [add_comm (u _) (w _)]

theorem local_abel (k : ℕ) :
    localMean ρ v (blend u w) k = localMean ρ v (blend w u) k := by
  simp only [localMean,block_abel u w]

theorem contract_second :
    localMean ρ v (blend u w) 2 ≤ localMean ρ v u 2 := by
  rw [local_abel]
  apply ρ.mon
  intro σ
  dsimp only
  let g := block (v σ) u
  rw [← translated (fun x => (block (v σ) u x)^2) w]
  apply (Law.uniform G).mon
  intro x
  dsimp only
  rw [block_blend]
  exact (Law.uniform J).square (fun j => g (x+w j))

theorem shifted_power (k : ℕ) :
    (((ρ.prod (Law.uniform G)).prod (Law.uniform J)).E
      (fun z => block (v z.1.1) u (z.1.2 + w z.2) ^ k)) = localMean ρ v u k := by
  rw [Law.prod_eval,Law.prod_eval,localMean]
  apply congrArg
  funext σ
  change avg (fun x => block (fun y => (block (v σ) u y)^k) w x) = _
  exact translated _ _

theorem blend_cross :
    (((ρ.prod (Law.uniform G)).prod (Law.uniform J)).E
      (fun z => block (v z.1.1) u (z.1.2+w z.2) * block (v z.1.1) (blend w u) z.1.2)) =
    (((ρ.prod (Law.uniform G)).prod (Law.uniform J)).E
      (fun z => block (v z.1.1) (blend w u) z.1.2 ^ 2)) := by
  simp only [Law.prod_eval,Law.mul_right,Law.const,block_blend w u]
  simp only [block,avg,sq]



theorem blend_error (h : ∀ σ x, |v σ x| ≤ 1) (k : ℕ) :
    (localMean ρ v u k - localMean ρ v (blend u w) k)^2 ≤
      (k:ℝ)^2 * (localMean ρ v u 2 - localMean ρ v (blend u w) 2) := by
  let d := ((ρ.prod (Law.uniform G)).prod (Law.uniform J))
  let a (z : (Ω × G) × J) := block (v z.1.1) u (z.1.2+w z.2)
  let b (z : (Ω × G) × J) := block (v z.1.1) (blend w u) z.1.2
  have he (m : ℕ) : d.E (fun z => a z ^ m) = localMean ρ v u m :=
    shifted_power ρ v u w m
  have hf (m : ℕ) : d.E (fun z => b z ^ m) = localMean ρ v (blend u w) m := by
    rw [local_abel]
    simp only [d,b,Law.prod_eval,Law.const,localMean,avg]
  have hd := d.power_deviation a b
    (fun z => (Law.uniform I).abs_bound fun _ => h _ _)
    (fun z => (Law.uniform (J × I)).abs_bound fun _ => h _ _) k
  rw [d.deviation a b (blend_cross ρ v u w),he,hf,he,hf] at hd
  exact hd

theorem blend_compare (h : ∀ σ x, |v σ x| ≤ 1) (k : ℕ) :
    (localMean ρ v u k - localMean ρ v w k)^2 ≤
      2*(k:ℝ)^2 * ((localMean ρ v u 2 - localMean ρ v (blend u w) 2) +
        (localMean ρ v w 2 - localMean ρ v (blend w u) 2)) := by
  have ha := blend_error ρ v u w h k
  have hb := blend_error ρ v w u h k
  rw [local_abel ρ v w u k] at hb
  linarith only [ha,hb,sq_nonneg (localMean ρ v u k + localMean ρ v w k -
    2*localMean ρ v (blend u w) k)]

end Window
end Hubbard
