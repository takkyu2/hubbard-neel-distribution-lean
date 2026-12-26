module

public import Hubbard.SingleBlock
public import Hubbard.SpinGlue
public import Hubbard.ElectronicTest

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


theorem rail_back (h : x ≠ y) :
    rail o false y x * rail o true x y = -oriented o x y := by
  rw [rail,rail,cross o h.symm,ite_eq_right (by decide),zero_sub,
    oriented,(turn_far o h true false).eq];rfl

theorem mask_back (h : x ≠ y) :
    active x y * rail o false y x =
      rail o false y x * (n o x true * (1-n o y true)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  simp only [active,rail,bilinear,create,destroy,← Matrix.mulVec_mulVec,good_action,
    c_action,n_eq,number_action,Matrix.sub_mulVec,Matrix.one_mulVec,Pi.sub_apply]
  cases a : σ (x,true) <;> cases b : σ (y,true) <;>
    cases c : σ (x,false) <;> cases d : σ (y,false) <;>
    simp [defect,h,h.symm,a,b,c,d]

theorem raise_rail (h : x ≠ y) :
    active x y * rail o false y x = -(oriented o x y * rail o true y x) := by
  rw [mask_back o h,← reverse_rail o h.symm,← mul_assoc,rail_back o h,neg_mul]



def clean (S : Finset X) := tag S.toList

theorem tag_contains {l : List X} (hi : i ∈ l) : good i * tag l = tag l := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    rw [tag_cons]
    rcases List.mem_cons.mp hi with rfl|h
    · rw [← mul_assoc,good_sq]
    rw [← mul_assoc,(good_comm i k).eq,mul_assoc,ih h]

theorem clean_aligned (S : Finset X) : Aligned (clean S) :=
  fun i => (tag_comm (fun j => bad_comm j i) _).symm

theorem clean_norm (S : Finset X) : ‖clean S‖ ≤ 1 := tag_norm _

theorem clean_contains (hi : i ∈ S) : good i * clean S = clean S :=
  tag_contains (Finset.mem_toList.mpr hi)

theorem clean_fixed (hi : i ∈ S) : clean S * good i = clean S := by
  rw [← ((clean_aligned S).good_commute i).eq,clean_contains hi]

theorem clean_bad (hi : i ∈ S) : bad i * clean S = 0 := by
  conv_lhs => rhs;rw [← clean_contains hi]
  rw [← mul_assoc,bad_good,zero_mul]

theorem clean_sq (S : Finset X) : clean S * clean S = clean S := by
  suffices ∀ l : List X, (∀ i ∈ l, i ∈ S) → tag l * clean S = clean S from
    this S.toList (by simp)
  intro l
  induction l with
  | nil => simp [tag]
  | cons i l ih =>
    intro h
    rw [tag_cons,mul_assoc,ih (fun k hk => h k (by simp [hk])),clean_contains (h i (by simp))]

theorem clean_adj (S : Finset X) : (clean S)ᴴ = clean S := by
  suffices ∀ l : List X, (tag l)ᴴ = tag l from this S.toList
  intro l
  induction l with
  | nil => simp [tag]
  | cons i l ih =>
    have hc := tag_comm (fun j => (Commute.one_right _).sub_right (bad_comm j i)) l
    rw [tag_cons,Matrix.conjTranspose_mul,ih,good_adj]
    exact hc.eq



theorem clean_active (hx : x ∈ S) (hy : y ∈ S) :
    clean S * active x y = clean S := by
  rw [active,← mul_assoc,clean_fixed hx,clean_fixed hy]

theorem relay (h : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) :
    clean S * rail o false y x = -(oriented o x y * (clean S * rail o true y x)) := by
  conv_lhs => lhs;rw [← clean_active hx hy]
  rw [mul_assoc,raise_rail o h,mul_neg,← mul_assoc,show clean S * oriented o x y = oriented o x y * clean S from
    tag_comm (aligned_oriented o x y) _,
    mul_assoc]

theorem clean_test (S : Finset X) (o : Ordering X) :
    Test o S.card (clean S) := by
  refine ⟨fun i => Or.inl (clean_aligned S i),clean_norm S,S,le_rfl,?_⟩
  intro x y a b hx hy
  suffices ∀ l : List X, (∀ i ∈ l, i ∈ S) →
      Commute (tag l) (bilinear o x a y b) from this S.toList (by simp)
  intro l
  induction l with
  | nil => exact fun _ => Commute.one_left _
  | cons i l ih =>
    intro g
    have hi := g i (by simp)
    exact ((Commute.one_left _).sub_left
      (bad_bil_away o (by grind) (by grind) a b)).mul_left (ih (fun k hk => g k (by simp [hk])))


variable {L : ℕ} (he : Even (L+3)) (ω : Ordering (Site L))
local notation "Λ" => squareBox he

theorem peel {x y : Site L} {S : Finset (Site L)} (hx : x ∈ S) (hy : y ∈ S)
    (h : 0 < multiplicity Λ x y) (R : Operator (Site L)) :
    (-2:ℝ) • (clean S * (rail ω false y x * R)) =
      seat ω x y * bracket (spinGenerator he ω)
        (seat ω y x * (clean S * (rail ω true y x * R))) := by
  obtain ⟨d,hd⟩ := edge_witness he h
  have hn : x ≠ y := by
    have h' : d.1 ≠ tip Λ d := (squareBox he).ne _ _
    rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h'
    exact h'.symm
  rw [one_block he ω d hd,← mul_assoc,relay ω hn hx hy,neg_mul,neg_smul,smul_neg,
    neg_neg,mul_assoc,mul_assoc (clean S)]


end Charge
end Hubbard.Electron
