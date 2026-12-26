module

public import Hubbard.MaskProduct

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


namespace Mask

variable {f g : X → Table}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Operator X →L[ℝ] E}

variable {I : Type} [Fintype I] [DecidableEq I] {u : I → ℂ}



theorem disk_chord {z : ℂ} (h : ‖z‖ ≤ 1) :
    ∃ (w : ℂ) (t : ℝ), ‖w‖ = 1 ∧ t ∈ Set.Icc 0 1 ∧ z = t • w + (1-t) • (-w) := by
  let w := Complex.exp (z.arg * Complex.I)
  refine ⟨w,(1+‖z‖)/2,by simp [w,Complex.norm_exp],⟨by positivity,by linarith⟩,?_⟩
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I z]
  change (‖z‖:ℂ) * w = _
  simp only [Complex.real_smul]
  push_cast
  ring

theorem norm_chord {x y : E} {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) :
    ‖t • x + (1-t) • y‖ ≤ c := by
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ht.1)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2))).trans_eq (by ring)

theorem disk_bound (F : (I → ℂ) → E) (h : ∀ x, (∀ i, ‖x i‖ = 1) → ‖F x‖ ≤ c)
    (hm : ∀ (x : I → ℂ) (i : I) (z w : ℂ) (t : ℝ),
      F (Function.update x i (t • z + (1-t) • w)) =
        t • F (Function.update x i z) + (1-t) • F (Function.update x i w))
    (hu : ∀ i, ‖u i‖ ≤ 1) : ‖F u‖ ≤ c := by
  suffices ∀ S : Finset I, ∀ x : I → ℂ,
      (∀ i, ‖x i‖ ≤ 1) → (∀ i ∉ S, ‖x i‖ = 1) → ‖F x‖ ≤ c from
    this Finset.univ u hu (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun x _ hh => h x (fun i => hh _ (by simp))
  | @insert i S hi ih =>
    intro x hx hh
    have he (z : ℂ) (hz : ‖z‖ = 1) : ‖F (Function.update x i z)‖ ≤ c := by
      apply ih
      · intro j
        by_cases hj : j=i
        · simpa [hj] using hz.le
        simpa [Function.update_of_ne hj] using hx j
      intro j hj
      by_cases hg : j=i
      · simpa [hg] using hz
      simpa [Function.update_of_ne hg] using hh j (by simp [hg,hj])
    obtain ⟨z,t,hz,ht,heq⟩ := disk_chord (hx i)
    have ha := hm x i z (-z) t
    rw [← heq,Function.update_eq_self] at ha
    rw [ha]
    exact norm_chord ht (he z hz) (he _ (by rw [norm_neg,hz]))



omit [Fintype X] in
theorem prod_update (S : Finset X) (x : X × Bool → ℂ) (p : X × Bool) (r : X → Bool)
    (z w : ℂ) (t : ℝ) :
    (∏ i ∈ S, Function.update x p (t • z + (1-t) • w) (i,r i)) =
      t • (∏ i ∈ S, Function.update x p z (i,r i)) +
      (1-t) • (∏ i ∈ S, Function.update x p w (i,r i)) := by
  let rest := ∏ i ∈ S.erase p.1, x (i,r i)
  have hs (a : ℂ) : (∏ i ∈ S.erase p.1, Function.update x p a (i,r i)) = rest := by
    refine Finset.prod_congr rfl fun i hi => Function.update_of_ne ?_ _ _
    exact fun e => (Finset.mem_erase.mp hi).1 (congrArg Prod.fst e)
  have he (a : ℂ) : (∏ i ∈ S, Function.update x p a (i,r i)) =
      (if p.1 ∈ S ∧ (p.1,r p.1)=p then a else if p.1 ∈ S then x (p.1,r p.1) else 1) * rest := by
    by_cases h : p.1 ∈ S
    · rw [← Finset.mul_prod_erase _ _ h,hs]
      simp only [h,true_and,ite_true,Function.update_apply]
    have hh := hs a
    rw [Finset.erase_eq_of_notMem h] at hh
    simpa [h] using hh
  simp only [he]
  split
  · rw [add_mul,smul_mul_assoc,smul_mul_assoc]
  · module

theorem bits_update (S : Finset X) (x : X × Bool → ℂ) (p : X × Bool)
    (z w : ℂ) (t : ℝ) :
    bits S (Function.curry (Function.update x p (t • z + (1-t) • w))) =
      t • bits S (Function.curry (Function.update x p z)) +
      (1-t) • bits S (Function.curry (Function.update x p w)) := by
  simp only [bits,packed,← Matrix.mul_smul,← mul_add,← Matrix.diagonal_smul,Matrix.diagonal_add]
  congr 2
  funext σ
  exact prod_update _ _ _ (fun i => σ (i,true)) _ _ _



theorem Product.disk (h : Product S A)
    (hf : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ v : X → Bool → ℂ, (∀ i a, ‖v i a‖ = 1) →
      ‖W (z • bits S v)‖ ≤ c) :
    ‖W (Charge.clean S * A)‖ ≤ c := by
  obtain ⟨z,u,hz,hu,he⟩ := h.restrict_bits
  rw [he]
  refine disk_bound (u:=Function.uncurry u) (fun x => W (z • bits S (Function.curry x)))
    (fun x hx => hf _ hz _ (fun i a => hx (i,a))) ?_ (fun i => hu i.1 i.2)
  intro x p y w t
  rw [bits_update,smul_add,smul_comm z t,smul_comm z (1-t),map_add,map_smul W t,map_smul W (1-t)]


end Mask

end Charge
end Hubbard.Electron
