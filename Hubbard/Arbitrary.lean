module

public import Spec
public import Hubbard.Transport
public import Hubbard.Mixed

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

namespace Moved

variable {o p : Ordering X} {U : Operator X} (h : Moved o p (Equiv.refl X) U)
variable (G : Lattice X)

include h

theorem at_bilinear (i j : X) (s t : Bool) :
    act U (bilinear o i s j t) = bilinear p i s j t := h.bilin i j s t

theorem at_pair (i : X) : act U (Delta o i) = Delta p i := by
  have hl (s : Bool) : act U (destroy o i s) = destroy p i s := h.letter i s false
  rw [Delta,h.gate.act_mul,hl,hl]
  rfl

theorem along_eq (a : ℝ × ℝ × ℝ) : act U (along G o a) = along G p a := by
  simp only [along,Mx,My,Mz,staggered,average,sx,sy,sz,n,plus,minus,act_add,act_sub,act_sum,
    act_smul,h.at_bilinear]

theorem spin_square : act U (sqSpin G o) = sqSpin G p := by
  simp only [sqSpin,act_add,Gate.pow h.gate,Mx,My,Mz,staggered,average,sx,sy,sz,n,plus,minus,
    act_sub,act_sum,act_smul,h.at_bilinear]

theorem field_eq : act U (field o) = field p := by
  simp only [field,average,act_smul,act_sum,h.at_pair]

theorem field_square : act U ((field o)ᴴ * field o) = (field p)ᴴ * field p := by
  rw [h.gate.act_mul,act_adj,h.field_eq]

theorem charge_eq : act U (Electron.charge G o) = Electron.charge G p := by
  simp only [Electron.charge,staggered,average,CDW,n,act_smul,act_sum,act_sub,act_add,
    h.at_bilinear,h.gate.one]

theorem pseudo_eq (a : ℝ × ℝ × ℝ) :
    act U (pseudoAlong G o a) = pseudoAlong G p a := by
  simp only [pseudoAlong,pseudoX,pseudoY,pseudoZ,act_smul,act_add,act_sub,
    act_adj,h.field_eq,h.charge_eq]

theorem product_eq {A B : (ℝ × ℝ × ℝ) → Operator X} (he : ∀ a, act U (A a) = B a)
    (w : List (ℝ × ℝ × ℝ)) : act U (w.map A).prod = (w.map B).prod := by
  induction w with
  | nil => exact h.gate.one
  | cons a w ih => rw [List.map_cons,List.prod_cons,h.gate.act_mul,ih,he,List.map_cons,List.prod_cons]

end Moved
end Hubbard.Electron

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Electron

namespace Problem.Instance
variable (s : Instance)

def basis : Operator (Site s.L) := (moved s.o (spinOrder _) (Equiv.refl _)).choose
theorem moved_basis : Moved s.o (spinOrder _) (Equiv.refl _) s.basis :=
  (moved s.o (spinOrder _) (Equiv.refl _)).choose_spec

def canonicalize (ψ : Ket (Site s.L)) := s.basisᴴ *ᵥ ψ

theorem from_basis (ψ : Ket (Site s.L)) : s.basis *ᵥ s.canonicalize ψ = ψ :=
  Gate.undo s.moved_basis.gate ψ

theorem ground {ψ : Ket (Site s.L)} {u : ℝ} (h : Ground s.G s.o s.t u ψ) :
    Electron.Square.GS s.even s.t u (s.canonicalize ψ) :=
  (s.moved_basis.ground (.refl s.G) _ _ _).mp (by rwa [s.from_basis])

def sample : Sample := ⟨s.L,s.even,s.t,s.u,s.ht,s.hu,s.canonicalize s.v,s.ground s.rep⟩
def negative : s.sample.Attractive := ⟨s.canonicalize s.w,s.ground s.att⟩

theorem singlet : Singlet s.o s.v := by
  rw [← s.from_basis s.v,s.moved_basis.singlet]
  exact s.sample.spin

theorem singlet_att : Singlet s.o s.w := by
  rw [← s.from_basis s.w,s.moved_basis.singlet]
  exact Electron.Square.attractive_singlet s.negative.2 s.ht s.hu

theorem unique {v} (h : Ground s.G s.o s.t s.u v) : ∃ z : ℂ, v = z • s.v :=
  s.rep.any_unique (volume_even s.even) (square_connected s.even) s.ht s.hu (squareMatching s.even) h

theorem unique_att {w} (h : Ground s.G s.o s.t (-s.u) w) : ∃ z : ℂ, w = z • s.w := by
  obtain ⟨z,hz⟩ := Electron.Square.attractive_unique (s.ground s.att) (s.ground h) s.ht s.hu
  exact ⟨z,by rw [← s.from_basis w,hz,Matrix.mulVec_smul,s.from_basis]⟩

theorem transport (v : Ket (Site s.L)) (A : Operator (Site s.L)) :
    ev v A = ev (s.canonicalize v) (act s.basis A) := by
  change _ = ev _ (s.basisᴴ * A * s.basis)
  rw [← ev_post,s.from_basis]

theorem q_eq : s.qV = s.sample.Q := by
  rw [qV,q,s.transport,s.moved_basis.spin_square]
  rfl

theorem p_eq : s.pV = s.sample.P s.negative := by
  rw [pV,p,s.transport,s.moved_basis.field_square]
  rfl

theorem pair : s.pV = 2/3 * s.qV := by
  rw [s.q_eq,s.p_eq]
  exact s.sample.pair s.negative


theorem moments (v : Ket (Site s.L)) (A : Operator (Site s.L)) (k : ℕ) :
    moment v A k = moment (s.canonicalize v) (act s.basis A) k := by
  rw [Electron.moment,Electron.moment,← Gate.mean s.moved_basis.gate,s.from_basis]

theorem rep_eq (a : Vector3) (k : ℕ) :
    s.repMoment a k = s.sample.component a k := by
  rw [repMoment,spin,s.moments,s.moved_basis.along_eq]
  rfl

theorem att_eq (a : Vector3) (k : ℕ) :
    s.attMoment a k = moment s.negative.val (s.sample.B a) k := by
  change moment s.w (pseudoAlong s.G s.o a) k = _
  rw [s.moments,s.moved_basis.pseudo_eq]
  rfl

theorem charge_eq (k : ℕ) :
    s.chargeMoment k = moment s.negative.val (charge s.sample.G s.sample.o) k := by
  rw [chargeMoment,staggeredCharge,s.moments,s.moved_basis.charge_eq]
  rfl

theorem spectral {v : Ket (Site s.L)} {A : Operator (Site s.L)} {μ : ProbabilityMeasure ℝ} :
    Spectral v A μ ↔ Measured (s.canonicalize v) (act s.basis A) μ := by
  constructor
  · intro h
    apply Measured.push s.moved_basis.gate
    rw [s.from_basis]
    exact h
  intro h
  have hh := Measured.pull s.moved_basis.gate h
  rw [s.from_basis] at hh
  exact hh

theorem read_spin {a : Vector3} (ha : UnitAxis a) :
    Spectral s.v (s.spin a) s.sample.μ := by
  apply s.spectral.mpr
  rw [spin,s.moved_basis.along_eq]
  exact s.sample.read_component ha

theorem read_eta {a : Vector3} (ha : UnitAxis a) :
    Spectral s.w (s.pairDensity a) s.sample.μ := by
  change Spectral s.w (pseudoAlong s.G s.o a) _
  apply s.spectral.mpr
  rw [s.moved_basis.pseudo_eq]
  exact s.sample.read_pseudo s.negative ha

theorem read_charge : Spectral s.w s.staggeredCharge s.sample.ν := by
  apply s.spectral.mpr
  rw [staggeredCharge,s.moved_basis.charge_eq]
  exact s.sample.read_cdw s.negative

theorem product_eq (w : List Vector3) : s.product w = Mixed.quantum s.sample w := by
  change ev s.v (w.map (along s.G s.o)).prod = _
  rw [s.transport,s.moved_basis.product_eq (s.moved_basis.along_eq s.G)]
  rfl

theorem product_eta (w : List Vector3) : s.pseudoProduct w = s.product w := by
  change ev s.w (w.map (pseudoAlong s.G s.o)).prod = _
  rw [s.product_eq,s.transport,s.moved_basis.product_eq (s.moved_basis.pseudo_eq s.G)]
  exact Mixed.pseudo_exact s.sample s.negative w

end Problem.Instance
end Hubbard
