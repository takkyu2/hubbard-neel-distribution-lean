module

public import Hubbard.Beam

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open Electron Electron.Record Electron.Charge Electron.Exchange
open scoped ComplexOrder Matrix.Norms.L2Operator
local notation "ω" => spinOrder M
variable (Λ : Electron.Lattice M) {i j k : M} {F G : Operator M} {r u : ℝ}

def resolveAt (i : M) (A : Operator M) :=
  beam Λ i * A * beam Λ i + Zsite i * (beam Λ i * A * beam Λ i) * Zsite i

def resetAt (i : M) : Operator M →ₗ[ℂ] Operator M where
  toFun A := Cut.eraseAt ω i (resolveAt Λ i A)
  map_add' A B := by
    simp only [resolveAt,mul_add,add_mul,map_add]
    abel
  map_smul' z A := by
    simp only [resolveAt,Matrix.mul_smul,Matrix.smul_mul,map_smul,← smul_add,RingHom.id_apply]

theorem reset_apply (i : M) (A : Operator M) :
    resetAt Λ i A = Cut.eraseAt ω i (resolveAt Λ i A) := rfl

theorem reset_positive (i : M) (h : F.PosSemidef) : (resetAt Λ i F).PosSemidef := by
  have hh := h.conjTranspose_mul_mul_same (beam Λ i)
  rw [beam_adj] at hh
  have hz := hh.conjTranspose_mul_mul_same (Zsite i)
  rw [Zadj] at hz
  rw [reset_apply,resolveAt]
  exact Cut.erase_positive ω i (hh.add hz)

theorem erase_good (i : M) : Cut.eraseAt ω i (good i) = 1 := by
  rw [good,map_sub,Cut.erase_bad,Cut.erase_one,ite_eq_left rfl,sub_zero]

theorem reset_one (i : M) : resetAt Λ i 1 = 1 := by
  rw [reset_apply,resolveAt,mul_one,beam_sq,beam_pair,erase_good]

theorem reset_X (i : M) : resetAt Λ i (Xsite Λ i) = 1 := by
  rw [reset_apply,resolveAt,beam_X,beam_sq,beam_pair,erase_good]

theorem reset_Z (i : M) : resetAt Λ i (Zsite i) = 0 := by
  rw [reset_apply,resolveAt,beam_Z,mul_zero,zero_mul,zero_add,map_zero]

theorem reset_zero (i : M) (h : good i * F * good i = 0) : resetAt Λ i F = 0 := by
  have hx : beam Λ i * F * beam Λ i = 0 := by
    calc
      _ = beam Λ i * (good i * F * good i) * beam Λ i := by
        rw [← mul_assoc,← mul_assoc,beam_good,mul_assoc _ (good i),good_beam]
      _ = 0 := by rw [h,mul_zero,zero_mul]
  rw [reset_apply,resolveAt,hx,mul_zero,zero_mul,zero_add,map_zero]

theorem reset_far (h : ∀ A, Support.In ω {i} A → Commute A F) :
    resetAt Λ i F = F := by
  have hi : i ∈ ({i} : Finset M) := Finset.mem_singleton_self i
  have hz : Commute (Zsite i) F := h _ ((Support.occ ω hi true).sub (Support.occ ω hi false))
  have hb : Commute (beam Λ i) F := by
    apply h
    rw [beam,split_good ω,Xeq]
    exact (((Support.single_site ω hi true).add (Support.single_site ω hi false)).add
      (((Support.bil ω hi hi true false).add (Support.bil ω hi hi false true)).scale _)).scale _
  have h₁ : resolveAt Λ i F = good i * F := by
    have he : beam Λ i * F * beam Λ i = beam Λ i * F := by
      rw [mul_assoc,← hb.eq,← mul_assoc,beam_sq]
    rw [resolveAt,he,← mul_assoc,mul_assoc _ F,← hz.eq,← mul_assoc,← add_mul,beam_pair]
  have hl := h _ (local_lower ω hi)
  have hd : Commute (bad i) F := by
    rw [show bad i = 1 - good i by simp [good],split_good ω]
    exact (Commute.one_left _).sub_left
      (h _ ((Support.single_site ω hi true).add (Support.single_site ω hi false)))
  rw [reset_apply,h₁]
  change good i * (good i * F) * good i + (lower ω i)ᴴ * (good i * F) * lower ω i = F
  have hg : Commute (good i) F := (Commute.one_left _).sub_left hd
  have hx : good i * lower ω i = lower ω i := by rw [good,sub_mul,one_mul,lower_bad,sub_zero]
  rw [← mul_assoc,good_sq,mul_assoc,← hg.eq,← mul_assoc,good_sq,
    mul_assoc _ _ (lower ω i),mul_assoc,← hl.eq,← mul_assoc _ (lower ω i),hx,
    ← mul_assoc,lower_sq,← add_mul,good,sub_add_cancel,one_mul]

theorem reset_bad (i j : M) :
    resetAt Λ i (bad j) = if i = j then 0 else bad j := by
  split
  next he =>
    subst j
    exact reset_zero Λ i (by rw [good_bad,zero_mul])
  next he =>
    exact reset_far Λ (fun _ h => (away_local h (by simpa using Ne.symm he)).symm)

theorem reset_site_X (i j : M) :
    resetAt Λ i (Xsite Λ j) = if i = j then 1 else Xsite Λ j := by
  split
  next he => subst j; exact reset_X Λ i
  next he =>
    have hj : j ∉ ({i} : Finset M) := by simpa using Ne.symm he
    apply reset_far
    intro A h
    exact ((h j j true false hj hj).add_right (h j j false true hj hj)).smul_right _

theorem reset_site_Z (i j : M) :
    resetAt Λ i (Zsite j) = if i = j then 0 else Zsite j := by
  split
  next he => subst j; exact reset_Z Λ i
  next he =>
    have hj : j ∉ ({i} : Finset M) := by simpa using Ne.symm he
    apply reset_far
    intro A h
    exact (h j j true true hj hj).sub_right (h j j false false hj hj)

theorem link_flip (h : i ≠ j) (d : Bool) : Flips i (link ω i j d) := by
  rw [Flips,link,mul_add,bad_bil_l ω h,bad_bil_r ω h,← add_mul,good,mul_sub,mul_one,
    sub_add_cancel]

theorem reset_link (k : M) (h : i ≠ j) (d : Bool) :
    resetAt Λ k (link ω i j d) = if k=i ∨ k=j then 0 else link ω i j d := by
  have hh (k l : M) (h : k ≠ l) : resetAt Λ k (link ω k l d) = 0 := by
    apply reset_zero
    rw [mul_assoc,link,add_mul,← bad_bil_l ω h,← bad_bil_r ω h,← mul_add,← mul_assoc,
      good_bad,zero_mul]
  split
  next he =>
    rcases he with rfl|rfl
    · exact hh _ _ h
    rw [link,add_comm]
    exact hh _ _ h.symm
  next he =>
    have hi : i ∉ ({k} : Finset M) := by simp;grind
    have hj : j ∉ ({k} : Finset M) := by simp;grind
    exact reset_far Λ (fun _ ha => (ha i j d d hi hj).add_right (ha j i d d hj hi))

end Transverse
end Hubbard
