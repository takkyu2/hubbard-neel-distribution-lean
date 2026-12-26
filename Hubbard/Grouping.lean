module

public import Hubbard.Spread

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
open Pieces Script
variable {L j m p : ℕ} {he : Even (L+3)}
    {t u e T r b c B C h : ℝ} {D I : Type} [Fintype I] {w : Script D}
    {Z : I → Finset (Site L)} {V : I → Operator (Site L)}

local notation "ω" => spinOrder (Site L)
local notation "Λ" => squareBox he
local notation "Wg" => shiba Λ ω



def clashes (Z : I → Finset (Site L)) (j : ℕ) (i : I) :=
  (Halo.grow (Z i) j).biUnion (Cube.labels Z)

theorem clashes_bound (hm : ∀ i, (Z i).card ≤ m)
    (hp : ∀ x, (Cube.labels Z x).card ≤ p) (i : I) :
    (clashes Z j i).card ≤ m*(2*j+1)^2*p := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun x _ => hp x).trans ?_
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((Halo.grow_card _ _).trans (Nat.mul_le_mul_right _ (hm i)))

theorem clash_of {i a : I} (h : ¬Disjoint (Z i) (Halo.grow (Z a) j)) :
    i ∈ clashes Z j a ∧ a ∈ clashes Z j i := by
  obtain ⟨x,hx,hg⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨y,hy,he⟩ := Finset.mem_biUnion.mp hg
  exact ⟨Finset.mem_biUnion.mpr ⟨x,hg,(Cube.mem_labels Z x i).mpr hx⟩,
    Finset.mem_biUnion.mpr ⟨y,Finset.mem_biUnion.mpr ⟨x,hx,Halo.symm he⟩,
      (Cube.mem_labels Z y a).mpr hy⟩⟩

theorem coloring {N : ℕ} (hn : 0 < N)
    (hc : ∀ i, (clashes Z j i).card < N) (s : Finset I) :
    ∃ f : I → Fin N, ∀ i ∈ s, ∀ l ∈ s, i ≠ l → f i = f l → Disjoint (Z i) (Halo.grow (Z l) j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hn⟩,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨f,hf⟩ := ih
    have hlt : ((clashes Z j a).image f).card < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      exact Finset.card_image_le.trans_lt (hc a)
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨Function.update f a z,?_⟩
    intro i hi l hl hil heq
    by_cases hia : i = a
    · subst i
      rw [Function.update_self,Function.update_of_ne hil.symm] at heq
      exact by_contra fun h => hz (Finset.mem_image.mpr ⟨l,(clash_of h).2,heq.symm⟩)
    by_cases hla : l = a
    · subst l
      rw [Function.update_of_ne hil,Function.update_self] at heq
      exact by_contra fun h => hz (Finset.mem_image.mpr ⟨i,(clash_of h).1,heq⟩)
    rw [Function.update_of_ne hia,Function.update_of_ne hla] at heq
    exact hf i ((Finset.mem_insert.mp hi).resolve_left hia)
      l ((Finset.mem_insert.mp hl).resolve_left hla) hil heq



theorem colors (hm : ∀ i, (Z i).card ≤ m)
    (hp : ∀ x, (Cube.labels Z x).card ≤ p) (j : ℕ) {N : ℕ} (hn : m*(2*j+1)^2*p < N) :
    ∃ f : I → Fin N, ∀ z, Apart (fun i : {i // f i = z} => Z i.val) j := by
  obtain ⟨f,hf⟩ := coloring (Nat.zero_le _ |>.trans_lt hn)
    (fun i => (clashes_bound hm hp i).trans_lt hn) Finset.univ
  exact ⟨f, fun _ i l hil => hf i.val (Finset.mem_univ _) l.val (Finset.mem_univ _)
    (mt Subtype.ext hil) (i.prop.trans l.prop.symm)⟩

theorem over_fibers {N : ℕ} (hn : 0 < N) (f : I → Fin N)
    (v : I → ℝ) (hh : 0 ≤ h) {P E : ℝ}
    (hs : ∀ z, (N*h)*|∑ i : {i // f i = z}, v i| ≤
      (Fintype.card {i // f i = z}:ℝ)*P + E) :
    h * |∑ i, v i| ≤ Fintype.card I * (P/N) + E := by
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have ha := Finset.sum_le_sum (s:=Finset.univ) (fun z _ => hs z)
  have he : ∑ z, (Fintype.card {i // f i = z}:ℝ) = Fintype.card I := by
    simpa using Fintype.sum_fiberwise f (fun _ => (1:ℝ))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,he,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ha
  apply le_of_mul_le_mul_left _ hn'
  rw [← mul_assoc,mul_add,show (N:ℝ) * (Fintype.card I * (P/N)) = Fintype.card I * P by
    field_simp]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hn'.le hh)) ha
  rw [← Fintype.sum_fiberwise f v]
  exact Finset.abs_sum_le_sum_abs _ _


end Signal
end Record
end Hubbard.Electron
