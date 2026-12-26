module

public import Hubbard.CoupledSlices
public import Hubbard.TwoLeg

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

def legsum (P : Op M) := twoLeg P 1 + twoLeg 1 P

theorem legsum_apply (P : Op M) (ψ : Ket M) :
    coeff (legsum P *ᵥ ψ) = P * coeff ψ + coeff ψ * Pᴴ := by
  simp [legsum,Matrix.add_mulVec,coeff_add,twoLeg_apply]

theorem legsum_add (P Q : Op M) : legsum (P+Q) = legsum P + legsum Q := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  simp only [legsum_apply,Matrix.add_mulVec,coeff_add,add_mul,mul_add,Matrix.conjTranspose_add]
  abel

theorem legsum_smul (r : ℝ) (P : Op M) :
    legsum ((r:ℂ) • P) = (r:ℂ) • legsum P := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  simp only [legsum_apply,Matrix.smul_mulVec,coeff_smul,smul_add,
    Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul]

theorem cp_expand (P : Op M) (x : ℝ) :
    cp (1+(x:ℂ) • P) = 1 + x • legsum P + (x*x) • cp P := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  simp only [← Complex.coe_smul,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    coeff_add,coeff_smul,cp_apply,legsum_apply,Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Complex.star_def,Complex.conj_ofReal,
    add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_add,
    smul_smul,Complex.ofReal_mul]
  abel

theorem approx_hop (i j : M) (a : ℝ) :
    Approx o ((a:ℂ) • legsum (c o i true * c o j false)) := by
  let P := c o i true * c o j false
  refine ⟨fun x => hop o i j (x*a),?_,?_,?_⟩
  · have he : amp (1 : Op M) = 1 := by ext; simp
    simp [hop,free,he]
  · have hd := (hasDerivAt_id' (0:ℝ)).mul_const a
    simp only [hop,lifted_amp,free,cp_expand]
    rw [Complex.coe_smul]
    simpa [Pi.add_def,P] using!
      (((hd.smul_const (legsum P)).const_add 1).add ((hd.mul hd).smul_const (cp P)))
  have he : ∀ᶠ x in 𝓝 (0:ℝ), 1+x*a ≠ 0 :=
    (show Continuous (fun x : ℝ => 1+x*a) by fun_prop).continuousAt.eventually_ne
      (by simp)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with x hx
  exact ⟨good_hop o i j hx,by rw [hop,lifted_amp]; exact .pure _⟩

theorem slice_increment (P : Op M) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x : ℝ, 0 ≤ x → Good o (1+(x:ℂ) • amp P)) :
    Slice o (fun x => 1+((x*a:ℝ):ℂ) • amp P) ((a:ℂ) • cp P) := by
  refine ⟨by simp,?_,?_⟩
  · simp only [lifted_add,lifted_smul,lifted_amp,lifted_one,Complex.coe_smul]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const a).smul_const (cp P)).const_add 1
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  rw [lifted_add,lifted_smul,lifted_amp,lifted_one]
  exact ⟨h _ (by positivity),.increment _ (by positivity)⟩

theorem approx_charge (i : M) {a : ℝ} (ha : 0 ≤ a) :
    Approx o ((a:ℂ) • cp (c o i true * c o i false)) :=
  ⟨_,slice_increment o _ ha (fun _ hx => good_charge o i hx)⟩

end Transverse
end Hubbard
