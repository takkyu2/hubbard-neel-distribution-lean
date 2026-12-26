module

public import Hubbard.AuxEdge
public import Hubbard.SpinGlue

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.SpinWords
open Electron Electron.Exchange Electron.Charge LocalTurn
variable {X : Type} [Fintype X] {A : Operator X} {o : Electron.Ordering X}
  {G : Electron.Lattice X} {ψ : Ket X} {L : ℕ} {he : Even (L+3)} {C : ℝ}

theorem on_defect (hA : ‖A‖ ≤ 1) {i : X} (hc : Commute (bad i) A) :
    ‖ev ψ (A * bad i)‖ ≤ (ev ψ (bad i)).re := by
  have h := Bound.expectation (bad i *ᵥ ψ) A
  rw [ev_post,bad_adj,hc.eq,mul_assoc,bad_sq,mass_proj ψ (bad_adj i) (bad_sq i)] at h
  have hn : 0 ≤ (ev ψ (bad i)).re := by
    rw [← mass_proj ψ (bad_adj i) (bad_sq i),← Bound.vec_mass]
    exact sq_nonneg _
  exact h.trans (mul_le_of_le_one_left hn hA)

/-- The defect projectors commute with the auxiliary spin. Repetitions
in the list of sites do not require an exclusion or an independence hypothesis. -/
theorem remove_tag (hA : ‖A‖ ≤ 1) (hc : ∀ j, Commute (bad j) A)
    (hψ : ∀ i, (ev ψ (bad i)).re ≤ C) (l : List X) :
    ‖ev ψ (A * tag l) - ev ψ A‖ ≤ l.length * C := by
  induction l with
  | nil => simp [tag]
  | cons i l ih =>
    have hh := (Bound.mul hA (tag_norm l)).trans_eq (by norm_num : (1:ℝ)*1=1)
    have hk := (tag_comm (fun j => bad_comm j i) l).symm
    have h := (on_defect hh ((hc i).mul_right hk)).trans (hψ i)
    have he : A * tag (i::l) = A * tag l - A * tag l * bad i := by
      rw [tag_cons,good,sub_mul,one_mul,hk.eq,mul_sub,mul_assoc]
    rw [he,ev_sub,sub_right_comm,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add ih h)

def physical (o : Electron.Ordering X) (w : Word X) : Operator X :=
  (w.map fun ib => bilinear o ib.1 ib.2 ib.1 (!ib.2)).prod

def auxSpin (G : Electron.Lattice X) (o : Electron.Ordering X) (w : Word X) : Operator X :=
  (w.map fun ib => liftLetter G o ib.1 ib.2).prod

theorem aux_norm (G : Electron.Lattice X) (o : Electron.Ordering X) (w : Word X) :
    ‖auxSpin G o w‖ ≤ 1 := by
  induction w with
  | nil => simp [auxSpin]
  | cons ib w ih =>
    obtain ⟨i,b⟩ := ib
    have hh : ‖liftLetter G o i b‖ ≤ 1 := by
      cases b
      · exact (Matrix.l2_opNorm_conjTranspose _).trans_le (norm_plus o G i)
      exact norm_plus o G i
    exact (Bound.mul hh ih).trans_eq (one_mul _)

theorem aux_comm (he : Even (L+3)) (w : Word (Site L)) (j : Site L) :
    Commute (bad j) (auxSpin (squareBox he) (spinOrder _) w) := by
  induction w with
  | nil => exact Commute.one_right _
  | cons ib w ih => exact (up_bad he ib.1 j ib.2).mul_right ih

theorem restrict_aux (he : Even (L+3)) (w : Word (Site L)) :
    physical (spinOrder _) w =
      auxSpin (squareBox he) (spinOrder _) w * tag (w.map Prod.fst) := by
  induction w with
  | nil => simp [physical,auxSpin,tag]
  | cons ib w ih =>
    obtain ⟨i,b⟩ := ib
    let o := spinOrder (Site L)
    let G := squareBox he
    have hh : bilinear o i b i (!b) = liftLetter G o i b * good i := by
      cases b
      · exact (up_good he i).2.symm
      exact (up_good he i).1.symm
    change bilinear o i b i (!b) * physical o w =
      liftLetter G o i b * auxSpin G o w * (good i * tag (w.map Prod.fst))
    have hv : Commute (good i) (auxSpin G o w) :=
      (Commute.one_left _).sub_left (aux_comm he w i)
    rw [hh,ih,mul_assoc,mul_assoc,← mul_assoc (good i),hv.eq,mul_assoc]

theorem decode_word {V : Operator X} (h : Decode G o V) (w : Word X) :
    act V (wordOp (relabel (up X) w)) = auxSpin G o w := by
  induction w with
  | nil => exact h.unit.one
  | cons ib w ih =>
    change act V (ladder (up X ib.1) ib.2 * wordOp (relabel (up X) w)) =
      liftLetter G o ib.1 ib.2 * auxSpin G o w
    rw [h.unit.act_mul,h.letters,ih]

theorem word_error (s : Sample) (w : Word s.sites) :
    ‖ev s.v (physical s.o w) - Axis.Moments (up _) s.encoded w‖ ≤ w.length * s.loss := by
  have h := remove_tag (aux_norm s.G s.o w) (aux_comm s.even w)
    (fun i => (s.local_loss i).le) (w.map Prod.fst)
  rw [List.length_map,← restrict_aux] at h
  have he : Axis.Moments (up _) s.encoded w = ev s.v (auxSpin s.G s.o w) := by
    rw [← decode_word s.dec]
    exact ev_post ..
  rwa [he]

end Hubbard.SpinWords
