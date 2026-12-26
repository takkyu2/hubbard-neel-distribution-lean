module

public import Hubbard.Coefficient

@[expose] public section
noncomputable section
open Classical XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Reflection
open Fermion

variable {M : Type} [Fintype M] {A B C : Op M}

theorem Preserves.sub (hb : Preserves A B) (hc : Preserves A C) : Preserves A (B - C) := by
  intro v hv
  rw [Matrix.sub_mulVec,Matrix.mulVec_sub,hb v hv,hc v hv,sub_zero]

theorem Preserves.add (hb : Preserves A B) (hc : Preserves A C) : Preserves A (B + C) := by
  intro v hv
  rw [Matrix.add_mulVec,Matrix.mulVec_add,hb v hv,hc v hv,add_zero]

theorem Preserves.mul (hb : Preserves A B) (hc : Preserves A C) : Preserves A (B * C) := by
  intro v hv
  rw [← Matrix.mulVec_mulVec]
  exact hb _ (hc v hv)

theorem Preserves.bracket (hb : Preserves A B) (hc : Preserves A C) :
    Preserves A (Fermion.bracket B C) := (hb.mul hc).sub (hc.mul hb)

theorem Preserves.unsmul {z : ℂ} (h : Preserves A (z • B)) (hz : z ≠ 0) : Preserves A B := by
  intro v hv
  have he := h v hv
  rw [Matrix.smul_mulVec,Matrix.mulVec_smul,smul_eq_zero] at he
  exact he.resolve_left hz

end Hubbard.Reflection

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open Reflection

def Lattice.Connected (G : Lattice X) : Prop :=
  ∀ P : X → Prop, (∀ i a, P i → P (G.next i a)) → ∀ i, P i → ∀ j, P j

theorem square_connected {L : ℕ} (he : Even (L+3)) : (squareBox he).Connected := by
  intro P h i hi j
  have hm (v : Site L) (a : Bool) (n : ℕ) (hv : P v) : P (v + n • project L (step a)) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [succ_nsmul,← add_assoc]; exact h _ a ih
  have hh := hm _ true (j.2-i.2).val (hm i false (j.1-i.1).val hi)
  have hj : i + (j.1-i.1).val • project L (step false) +
      (j.2-i.2).val • project L (step true) = j := by
    ext <;> simp [project,step,nsmul_eq_mul]
  rwa [hj] at hh

omit [Fintype X] in
theorem Lattice.next_ne (G : Lattice X) (i : X) (a : Bool) : G.next i a ≠ i := by
  intro hh
  have he := G.opposite i a
  rw [hh] at he
  nlinarith [G.unit i]

theorem comm_E (i j k l : X) :
    bracket (E i j) (E k l) = (if j = k then E i l else 0) - (if i = l then E k j else 0) :=
  bracket_E_E (order X) i j k l

theorem comm_density (i k l : X) :
    bracket (density i) (E k l) = (if i=k then E k l else 0) - (if i=l then E k l else 0) := by
  rw [density,comm_E]
  split_ifs <;> subst_vars <;> rfl

def hits (i j k l : X) : ℝ := if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 1 else 0

theorem comm_double {i j : X} (h : i ≠ j) (k l : X) :
    bracket (density i) (bracket (density j) (E k l)) =
      -(hits i j k l:ℂ) • E k l := by
  rw [comm_density,bracket_sub]
  by_cases hj : j = k
  · subst k
    by_cases he : j = l
    · subst l; simp [hits,h,bracket]
    simp [he,comm_density,h,hits,show bracket (density i) 0 = 0 by simp [bracket]]
  by_cases he : j = l
  · subst l
    simp [hj,comm_density,h,hits,show bracket (density i) 0 = 0 by simp [bracket]]
  simp [hj,he,hits,bracket]

open Reflection

theorem comm_bond {i j : X} (h : i ≠ j) (k l : X) :
    bracket (density i) (bracket (density j) (bond k l)) =
      -(hits i j k l:ℂ) • bond i j := by
  have hf : hits i j l k = hits i j k l := by simp only [hits,or_comm]
  rw [bond,bracket_add,bracket_add,comm_double h,comm_double h,hf,← smul_add,bond]
  unfold hits
  split
  · rename_i he
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [add_comm]
  simp

def multiplicity (G : Lattice X) (i j : X) := ∑ k, ∑ a, hits i j k (G.next k a)

theorem multiplicity_pos (G : Lattice X) (i : X) (a : Bool) : 0 < multiplicity G i (G.next i a) := by
  have hn (k l : X) : 0 ≤ hits i (G.next i a) k l := by unfold hits; split <;> norm_num
  apply Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun _ _ => hn k _)
  refine ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => hn _ _) ?_⟩
  exact ⟨a,Finset.mem_univ _,by simp [hits]⟩

theorem comm_kinetic (G : Lattice X) (t : ℝ) {i j : X} (h : i ≠ j) :
    bracket (density i) (bracket (density j) (kinetic G t)) =
      ((t:ℂ) * multiplicity G i j) • bond i j := by
  simp only [kinetic,bracket_smul,bracket_sum,comm_bond h,multiplicity,Complex.ofReal_sum,
    ← Finset.sum_smul,Finset.sum_neg_distrib,smul_smul,neg_mul_neg]

variable {G : Lattice X} {t : ℝ} {A : Op X}

theorem preserves_bond (ht : 0 < t) (hk : Preserves A (kinetic G t))
    (hd : ∀ i, Preserves A (density i)) (i : X) (a : Bool) : Preserves A (bond i (G.next i a)) := by
  have hh := (hd i).bracket ((hd (G.next i a)).bracket hk)
  rw [comm_kinetic G t (G.next_ne i a).symm] at hh
  exact hh.unsmul (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')
    (Complex.ofReal_ne_zero.mpr (multiplicity_pos G i a).ne'))

theorem preserves_directed (ht : 0 < t) (hk : Preserves A (kinetic G t))
    (hd : ∀ i, Preserves A (density i)) (i : X) (a : Bool) : Preserves A (E i (G.next i a)) := by
  have hb := preserves_bond ht hk hd i a
  have hh := hb.add ((hd i).bracket hb)
  have h : bond i (G.next i a) + bracket (density i) (bond i (G.next i a)) =
      (2 : ℂ) • E i (G.next i a) := by
    simp only [bond,bracket_add,comm_density,(G.next_ne i a).symm,ite_true,ite_false,two_smul]
    abel
  rw [h] at hh
  exact hh.unsmul (by norm_num)

theorem preserves_all (hc : G.Connected) (ht : 0 < t) (hk : Preserves A (kinetic G t))
    (hd : ∀ i, Preserves A (density i)) (i j : X) : Preserves A (E i j) := by
  refine hc (fun k => Preserves A (E i k)) ?_ i (hd i) j
  intro k a h
  by_cases he : i = G.next k a
  · rw [← he]; exact hd i
  have hh := h.bracket (preserves_directed ht hk hd k a)
  simpa only [comm_E,ite_true,he,ite_false,sub_zero] using hh

open Reflection
theorem density_apply (i : X) (v : Wave X) (σ : Config X) :
    (density i *ᵥ v) σ = if σ i then v σ else 0 := by
  rw [density,E,c_same,← Matrix.mulVec_mulVec,ladder_apply,ladder_apply]
  cases h : σ i
  · simp
  simp [← h]

variable {A : Op X} {v : Wave X} {σ τ : Config X}

def mask (v : Wave X) (σ : Config X) (s : Finset X) : Wave X :=
  fun τ => if ∀ i ∈ s, τ i = σ i then v τ else 0

theorem isolate (hd : ∀ i, Preserves A (density i)) (hv : A *ᵥ v = 0) (σ : Config X)
    (s : Finset X) : A *ᵥ mask v σ s = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    have he : mask v σ ∅ = v := by funext τ; simp [mask]
    rwa [he]
  | @insert i s _ ih =>
    have hl := hd i _ ih
    cases he : σ i
    · have hm : mask v σ (insert i s) = mask v σ s - (density i *ᵥ mask v σ s) := by
        funext τ
        rw [Pi.sub_apply,density_apply]
        cases ht : τ i <;> simp [mask,he,ht]
      rw [hm,Matrix.mulVec_sub,ih,hl,sub_zero]
    have hm : mask v σ (insert i s) = density i *ᵥ mask v σ s := by
      funext τ
      rw [density_apply]
      cases ht : τ i <;> simp [mask,he,ht]
    rwa [hm]

theorem kill_column (hd : ∀ i, Preserves A (density i)) (hv : A *ᵥ v = 0) (hn : v σ ≠ 0)
    (τ : Config X) : A τ σ = 0 := by
  have hm : mask v σ Finset.univ = Pi.single σ (v σ) := by
    funext ρ
    have he : (∀ i ∈ (Finset.univ : Finset X), ρ i = σ i) ↔ ρ = σ := by simp [funext_iff]
    simp only [mask,he,Pi.single_apply]
    split <;> subst_vars <;> rfl
  have hh := congrFun (isolate hd hv σ Finset.univ) τ
  rw [hm,Matrix.mulVec_single] at hh
  exact (mul_eq_zero.mp hh).resolve_right hn

def occupied (σ : Config X) := Finset.univ.filter fun i => σ i

theorem number_eq (σ : Config X) : number σ = (occupied σ).card := by
  simp [number,occupied,Finset.sum_boole]

theorem extra (he : number σ = number τ) (hn : σ ≠ τ) :
    ∃ i, σ i = false ∧ τ i = true := by
  by_contra! h
  have ht : occupied τ ⊆ occupied σ := by
    intro i hi
    simp [occupied] at hi ⊢
    cases e : σ i
    · exact (h i e hi).elim
    rfl
  rw [number_eq,number_eq] at he
  have heq := Finset.eq_of_subset_of_card_le ht he.le
  apply hn
  funext i
  have hh : i ∈ occupied τ ↔ i ∈ occupied σ := by rw [heq]
  simp [occupied] at hh
  exact hh.symm

theorem update_number (σ : Config X) (i : X) :
    number (Function.update σ i true) = number (Function.update σ i false) + 1 := by
  have h (b : Bool) : number (Function.update σ i b) =
      (if b then 1 else 0) + ∑ j ∈ Finset.univ.erase i, if σ j then 1 else 0 := by
    rw [number,← Finset.add_sum_erase _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp [h,add_comm]

open Reflection
variable {A : Op X} {σ τ : Config X}

def move (τ : Config X) (i j : X) := Function.update (Function.update τ i false) j true

theorem move_number {i j : X} (hi : τ i = true) (hj : τ j = false) :
    number (move τ i j) = number τ := by
  have hij : i ≠ j := by rintro rfl; simp_all
  have h1 : (Function.update τ i false) j = false := by simp [Function.update_of_ne hij.symm,hj]
  have h2 : Function.update (Function.update τ i false) j false = Function.update τ i false :=
    (congrArg _ h1.symm).trans (Function.update_eq_self _ _)
  have h3 : Function.update τ i true = τ := (congrArg _ hi.symm).trans (Function.update_eq_self _ _)
  rw [move,update_number,h2,← update_number,h3]

theorem mem_occupied (ρ : Config X) (k : X) : k ∈ occupied ρ ↔ ρ k = true := by
  simp [occupied]

theorem move_closer {i j : X} (hi : τ i = true) (hsi : σ i = false) (hsj : σ j = true) :
    (occupied (move τ i j) \ occupied σ).card < (occupied τ \ occupied σ).card := by
  have hij : i ≠ j := by rintro rfl; simp_all
  apply Finset.card_lt_card
  constructor
  · intro k hk
    simp [mem_occupied,move] at hk ⊢
    by_cases he : k = j
    · subst k; simp_all
    by_cases hf : k = i
    · subst k; simp [Function.update_of_ne he] at hk
    simpa [Function.update_of_ne he,Function.update_of_ne hf] using hk
  intro hh
  have hx := hh (show i ∈ occupied τ \ occupied σ by simp [occupied,hi,hsi])
  simp [mem_occupied,move,Function.update_of_ne hij] at hx

theorem move_action (v : Wave X) {i j : X} (hi : τ i = true) (hj : τ j = false)
    (hn : v (move τ i j) ≠ 0) : (E i j *ᵥ v) τ ≠ 0 := by
  have hij : i ≠ j := by rintro rfl; simp_all
  have hp (i : X) (w : Config X) : wavePhase (before (order X) i) w ≠ 0 :=
    left_ne_zero_of_mul (((before_sign (order X) i).wave w).trans_ne one_ne_zero)
  rw [E,← Matrix.mulVec_mulVec,c_action,c_action,ite_eq_left hi,ite_eq_left]
  · exact mul_ne_zero (hp _ _) (mul_ne_zero (hp _ _) hn)
  simp [Function.update_of_ne hij.symm,hj]

theorem propagate {τ : Config X} (hp : ∀ i j, Preserves A (E i j))
    (hs : ∃ v : Wave X, A *ᵥ v = 0 ∧ v σ ≠ 0) (he : number σ = number τ) :
    ∃ v : Wave X, A *ᵥ v = 0 ∧ v τ ≠ 0 := by
  by_cases hh : σ = τ
  · rwa [← hh]
  obtain ⟨i,hsi,hi⟩ := extra he hh
  obtain ⟨j,hj,hsj⟩ := extra he.symm (Ne.symm hh)
  obtain ⟨v,hv,hn⟩ := propagate (τ:=move τ i j) hp hs (he.trans (move_number hi hj).symm)
  exact ⟨_,hp i j v hv,move_action v hi hj hn⟩
termination_by (occupied τ \ occupied σ).card
decreasing_by exact move_closer hi hsi hsj

theorem irreducible {G : Lattice X} {t : ℝ} (hc : G.Connected) (ht : 0 < t) :
    Irreducible allowed (kinetic G t) density := by
  intro A hs hn hk hd v hv hz
  by_contra hne
  obtain ⟨σ,hσ⟩ := Function.ne_iff.mp hne
  have hσ' := hv σ hσ
  apply hn
  ext ρ τ : 1
  by_contra hτ
  have he : number σ = number τ := hσ'.trans (hs ρ τ hτ).2.symm
  obtain ⟨w,hw,h⟩ := propagate (preserves_all hc ht hk hd) ⟨v,hz,hσ⟩ he
  exact hτ (kill_column hd hw h ρ)

end Hubbard.Electron
