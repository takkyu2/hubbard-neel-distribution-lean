module

public import Hubbard.LocalSpinLimit
public import Hubbard.MatchedTransfer

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.SpinWords
open Electron Electron.Exchange Electron.Charge LocalTurn
variable {X : Type} [Fintype X] {A : Operator X} {o : Electron.Ordering X}
  {G : Electron.Lattice X} {ψ : Ket X} {L : ℕ} {he : Even (L+3)} {C : ℝ}

/-- Local pseudospin raises by creating a pair with the checkerboard sign. -/
def pairs (G : Electron.Lattice X) (o : Electron.Ordering X) (w : Word X) : Operator X :=
  (w.map fun ib => (G.sign ib.1:ℂ) •
    (if ib.2 then (Delta o ib.1)ᴴ else Delta o ib.1)).prod

theorem swap_letters (G : Electron.Lattice X) (o : Electron.Ordering X)
    (i : X) (b : Bool) :
    act (shiba G o) ((G.sign i:ℂ) • (if b then (Delta o i)ᴴ else Delta o i)) =
      bilinear o i b i (!b) := by
  have he : (G.sign i:ℂ) * G.sign i = 1 := by rw [← Complex.ofReal_mul,G.unit,Complex.ofReal_one]
  cases b
  · rw [ite_eq_right (by decide),act_smul,shiba_pair,smul_smul,he,one_smul]
    rfl
  rw [ite_eq_left rfl,act_smul,act_adj,shiba_pair,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,← adj_plus,Matrix.conjTranspose_conjTranspose,
    smul_smul,he,one_smul]
  rfl

theorem swap_word (G : Electron.Lattice X) (o : Electron.Ordering X) (w : Word X) :
    act (shiba G o) (pairs G o w) = physical o w := by
  induction w with
  | nil => exact (shiba_gate _ _).one
  | cons ib w ih =>
    change act (shiba G o) (((G.sign ib.1:ℂ) •
      (if ib.2 then (Delta o ib.1)ᴴ else Delta o ib.1)) * pairs G o w) =
      bilinear o ib.1 ib.2 ib.1 (!ib.2) * physical o w
    rw [(shiba_gate G o).act_mul,swap_letters,ih]

def repulsive (i : Problem.Instance) (w : Word Cell) :=
  ev i.v (physical i.o (relabel (project i.L) w))
def attractive (i : Problem.Instance) (w : Word Cell) :=
  ev i.w (pairs i.G i.o (relabel (project i.L) w))

theorem repulsive_eq (i : Problem.Instance) (w : Word Cell) :
    repulsive i w = expectation i.sample w := by
  have he := moved_word i.moved_basis (relabel (project i.L) w)
  rw [relabel_comp,show (Equiv.refl _) ∘ project i.L = project i.L from rfl] at he
  rw [repulsive,i.transport,he]
  rfl

theorem attractive_eq (i : Problem.Instance) (w : Word Cell) :
    attractive i w = repulsive i w := by
  rw [attractive,i.rep.any_transfer i.att (volume_even i.even) (square_connected i.even)
    i.ht i.hu (squareMatching i.even),swap_word]
  rfl

/-- Every fixed word of physical ladder operators has a limit at the original
sites. Both signs have the same limit with the appropriate local observables. -/
theorem local_words {ω : State} (hw : HeisMin ω) (hi : Isotropic ω)
    {s : ℕ → Problem.Instance} (hs : Problem.Simultaneous s) (w : Word Cell) :
    Tendsto (fun n => repulsive (s n) w) atTop (𝓝 (ω w)) ∧
    Tendsto (fun n => attractive (s n) w) atTop (𝓝 (ω w)) := by
  simp_rw [attractive_eq,repulsive_eq]
  have ht := physical_limit hw hi hs.strong w
  exact ⟨ht,ht⟩

end Hubbard.SpinWords
