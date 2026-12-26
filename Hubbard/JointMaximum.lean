module

public import Hubbard.GuardedCost

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix ComplexOrder
namespace Hubbard
open Fermion Electron Transverse
namespace LocalTurn
variable {X M : Type} [Fintype X] [Fintype M] {T : Op X} {p : ℝ} {ξ : Wave X}

def Highest (T : Op X) (p : ℝ) :=
  (∀ φ : Wave X, (ev φ T).re ≤ p * mass φ) ∧
    ∃ ξ : Wave X, mass ξ = 1 ∧ T *ᵥ ξ = (p:ℂ) • ξ

theorem has_highest (hh : T.IsHermitian) : ∃ p, Highest T p := by
  obtain ⟨e,ξ,hn,hp,he⟩ := bottom hh.neg
  have hz : -T - (e:ℂ) • 1 = ((-e:ℝ):ℂ) • 1 - T := by
    rw [Complex.ofReal_neg,neg_smul]
    abel
  rw [hz] at hp he
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at he
  refine ⟨-e,?_,ξ,hn,he.symm⟩
  intro φ
  have ht : 0 ≤ (ev φ (((-e:ℝ):ℂ) • 1 - T)).re := hp.re_dotProduct_nonneg _
  rw [ev_sub,ev_smul,ev_one,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re] at ht
  exact sub_nonneg.mp ht

def best (T : Op X) := if h : T.IsHermitian then (has_highest h).choose else 0

theorem highest_best (h : T.IsHermitian) : Highest T (best T) := by
  rw [best,dite_eq_left h]
  exact (has_highest h).choose_spec

theorem eigen_value (hn : mass ξ = 1) (he : T *ᵥ ξ = (p:ℂ) • ξ) :
    (ev ξ T).re = p := by
  have hz : ev ξ T = ev ξ ((p:ℂ) • 1) := by
    unfold ev
    rw [he,Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [hz,ev_smul,ev_one,hn,Complex.ofReal_one,mul_one,Complex.ofReal_re]

theorem Highest.attained (hh : Highest T p) : ∃ φ : Wave X, mass φ = 1 ∧ (ev φ T).re = p := by
  obtain ⟨φ,hn,he⟩ := hh.2
  exact ⟨φ,hn,eigen_value hn he⟩

theorem Highest.test (hh : Highest T p) (hn : mass ξ = 1) : (ev ξ T).re ≤ p := by
  simpa only [hn,mul_one] using hh.1 ξ

theorem Highest.unique {q : ℝ} (h : Highest T p) (k : Highest T q) : p = q := by
  obtain ⟨φ,hn,he⟩ := h.attained
  obtain ⟨χ,hc,hq⟩ := k.attained
  exact le_antisymm (he.symm.trans_le (k.test hn)) (hq.symm.trans_le (h.test hc))

def copyColumn (ξ : Wave X) (τ : Config X) : Op X :=
  Matrix.of fun i j => if j = τ then ξ i else 0

theorem copy_value (ξ : Wave X) (τ : Config X) (φ : Wave X) (i : Config X) :
    (copyColumn ξ τ *ᵥ φ) i = ξ i * φ τ := by
  simp [Matrix.mulVec,copyColumn,dotProduct,ite_mul]

theorem copy_eigen (he : T *ᵥ ξ = (p:ℂ) • ξ) (τ : Config X) :
    T * copyColumn ξ τ = (p:ℂ) • copyColumn ξ τ := by
  ext i j
  by_cases h : j = τ
  · subst j
    simpa only [Matrix.mul_apply,copyColumn,Matrix.of_apply,ite_true,Matrix.smul_apply,
      smul_eq_mul,Matrix.mulVec,dotProduct,Pi.smul_apply] using congrFun he i
  simp [Matrix.mul_apply,copyColumn,h]

theorem exists_entry (hn : mass ξ = 1) : ∃ σ : Config X, ξ σ ≠ 0 := by
  by_contra! h
  have hh : ξ = 0 := funext h
  rw [hh,mass_zero_wave] at hn
  exact zero_ne_one hn

theorem copy_nonzero (f : X ↪ M) {φ : Wave M} (hn : mass ξ = 1) (hφ : mass φ = 1) :
    ∃ τ, extendOp f (copyColumn ξ τ) *ᵥ φ ≠ 0 := by
  obtain ⟨σ,hs⟩ := exists_entry hn
  obtain ⟨k,hk⟩ := exists_entry hφ
  obtain ⟨⟨u,τ⟩,rfl⟩ := (splitConfig f).symm.surjective k
  change φ (glue f u τ) ≠ 0 at hk
  refine ⟨τ,fun hz => ?_⟩
  have hh := congrFun hz (glue f u σ)
  rw [extend_mulVec,copy_value] at hh
  exact mul_ne_zero hs hk hh

def play (f : X ↪ M) (V : Op M) (A : Op X) := act V (extendOp f A)

theorem play_copy (f : X ↪ M) {V : Op M} (hu : IsGate V) {φ : Wave M}
    (hn : mass ξ = 1) (hφ : mass φ = 1) :
    ∃ τ, play f V (copyColumn ξ τ) *ᵥ φ ≠ 0 := by
  obtain ⟨τ,ht⟩ := copy_nonzero f hn ((act_norm hu φ).trans hφ)
  refine ⟨τ,fun hz => ht ?_⟩
  have hh := congrArg (fun z => V *ᵥ z) hz
  simp only [play,act,Matrix.mulVec_mulVec,← mul_assoc,hu.rev,one_mul,Matrix.mulVec_zero] at hh
  rw [Matrix.mulVec_mulVec]
  exact hh

theorem play_mul (f : X ↪ M) {V : Op M} (hu : IsGate V) (A B : Op X) :
    play f V (A*B) = play f V A * play f V B := by
  rw [play,play,play,extend_mul,hu.act_mul]

theorem play_ladder (f : X ↪ M) (V : Op M) (i : X) (s : Bool) :
    play f V (ladder i s) = act V (ladder (f i) s) := by
  unfold play
  congr 1
  simpa only [wordOp_cons,wordOp_nil,mul_one,relabel_cons,relabel_nil] using
    extend_word f [(i,s)]

theorem play_comm {f : X ↪ M} {V F : Op M} (hu : IsGate V)
    (hc : ∀ i b, Commute (act V (ladder (f i) b)) F) (A : Op X) :
    Commute (play f V A) F := by
  have hw (w : Word X) : Commute (play f V (wordOp w)) F := by
    induction w with
    | nil =>
      rw [wordOp_nil,play,extend_one,hu.one]
      exact Commute.one_left _
    | cons y w ih =>
      obtain ⟨i,b⟩ := y
      rw [wordOp_cons,play_mul f hu,play_ladder]
      exact (hc i b).mul_left ih
  rw [matrix_expansion A]
  simp only [play,extend_sum,extend_smul,act_sum,act_smul]
  exact Commute.sum_left _ _ _ (fun σ _ =>
    Commute.sum_left _ _ _ (fun τ _ => (hw (matrixWord σ τ)).smul_left _))

theorem Highest.play_bound {V : Op M} (h : Highest T p) (f : X ↪ M)
    (hu : IsGate V) {φ : Wave M} (hn : mass φ = 1) : (ev φ (play f V T)).re ≤ p := by
  rw [play,act,← ev_post,extend_ev,Complex.re_sum]
  apply (Finset.sum_le_sum (s:=Finset.univ)
    (fun u _ => h.1 (XY.slice f (V *ᵥ φ) u))).trans
  rw [← Finset.mul_sum,mass_slice,act_norm hu,hn,mul_one]

theorem Highest.joint {V F : Operator M} {f : X ↪ Mode M} (h : Highest T p)
    (hu : IsGate V) (hf : Peak F (pressure F))
    (hc : ∀ i b, Commute (act V (ladder (f i) b)) F) :
    Joint F (play f V T) p := by
  refine ⟨fun _ hn => h.play_bound f hu hn,?_⟩
  obtain ⟨φ,hn,he⟩ := hf.2
  obtain ⟨ξ,hξ,ht⟩ := h.2
  obtain ⟨τ,hnz⟩ := play_copy f hu hξ hn
  let χ := play f V (copyColumn ξ τ) *ᵥ φ
  have hb : F *ᵥ χ = (pressure F:ℂ) • χ := comm_eigen (play_comm hu hc _) he
  have hk : play f V T *ᵥ χ = (p:ℂ) • χ := by
    unfold χ
    rw [Matrix.mulVec_mulVec,← play_mul f hu,copy_eigen ht]
    simp only [play,extend_smul,act_smul,Matrix.smul_mulVec]
  obtain ⟨z,hz⟩ := normalize_wave χ (mass_pos hnz)
  exact ⟨z • χ,hz,eigen_value hz (smul_eigen z hb),eigen_value hz (smul_eigen z hk)⟩

end LocalTurn
end Hubbard
