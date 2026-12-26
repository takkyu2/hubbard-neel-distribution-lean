module

public import Hubbard.Challenge
public import Hubbard.SmallTorus

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open scoped ComplexConjugate Matrix
namespace Hubbard.Interface
open HalfFilled
variable {m : ℕ} {o : HalfFilled.Order m} {t u : ℝ} {i : HalfFilled.Box}
  {v w : HalfFilled.Ket m} {A : HalfFilled.Operator m} {μ : ProbabilityMeasure ℝ}

def reduce (m : ℕ) (x : Cell) : Site m := (x.1,x.2)

def lift (i : Site m) : Cell := (i.1.val,i.2.val)

theorem checker_reduce (h : Even (m+1)) (x : Cell) :
    checker (reduce m x) = XY.Square.stagger x := by
  have hh (z : ℤ) : ∃ k : ℤ, ((z : ZMod (m+1)).val:ℤ) = (m+1) • k + z := by
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (((z : ZMod (m+1)).val:ℤ) - z) (m+1)).mp (by simp)
    exact ⟨k,by rw [nsmul_eq_mul,← hk,sub_add_cancel]⟩
  obtain ⟨a,ha⟩ := hh x.1
  obtain ⟨b,hb⟩ := hh x.2
  have he : lift (reduce m x) = (m+1) • (a,b) + x := Prod.ext ha hb
  change XY.Square.stagger (lift (reduce m x)) = _
  obtain ⟨k,hk⟩ := h
  rw [he,hk,add_smul,XY.Square.stagger_add,XY.Square.stagger_add,XY.Square.stagger_unit,one_mul]

theorem neighbour_flip (h : Even (m+1)) (i : Site m) (a : Bool) :
    checker (neighbour i a) = -checker i := by
  have he := checker_reduce h (lift i + step a)
  rw [XY.Square.stagger_add,show XY.Square.stagger (step a) = -1 from XY.Square.stagger_step a,
    mul_neg_one] at he
  have hh : reduce m (lift i + step a) = neighbour i a := by
    ext <;> simp [reduce,lift,neighbour]
  rw [hh] at he
  exact he

def lattice (h : Even (m+1)) : Electron.Lattice (Site m) :=
  ⟨neighbour,checker,fun i => XY.Square.stagger_unit (lift i),neighbour_flip h⟩

theorem count (m : ℕ) : Fintype.card (Site m) = (m+1)^2 := by
  simp [Site,sq]

theorem even_count (h : Even (m+1)) : Even (Fintype.card (Site m)) := by
  rw [count,sq]
  exact h.mul_right _

theorem connected (h : Even (m+1)) : (lattice h).Connected := by
  intro P hp i hi j
  have hm (v : Site m) (a : Bool) (n : ℕ) (hv : P v) :
      P (v + n • reduce m (step a)) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [succ_nsmul,← add_assoc]; exact hp _ a ih
  have hh := hm _ true (j.2-i.2).val (hm i false (j.1-i.1).val hi)
  have hj : i + (j.1-i.1).val • reduce m (step false) +
      (j.2-i.2).val • reduce m (step true) = j := by
    ext <;> simp [reduce,step,nsmul_eq_mul]
  rwa [hj] at hh

def matching (h : Even (m+1)) : Electron.Matching (lattice h) := by
  let d := reduce m (step false)
  let f (i : Site m) := if checker i = 1 then i+d else i-d
  have hs (i : Site m) : checker (f i) = -checker i := by
    dsimp [f]
    split
    · exact neighbour_flip h _ false
    have hh : checker (i-d+d) = -checker (i-d) := neighbour_flip h (i-d) false
    rw [sub_add_cancel] at hh
    rw [hh,neg_neg]
  have hi (i : Site m) : f (f i) = i := by
    change (if checker (f i) = 1 then f i+d else f i-d) = i
    rw [hs]
    have he : checker i * checker i = 1 := (lattice h).unit i
    rcases mul_self_eq_one_iff.mp he with ha|ha <;> norm_num [f,ha]
  exact ⟨⟨f,f,hi,hi⟩,hi,hs⟩

theorem hamiltonian (h : Even (m+1)) (o : HalfFilled.Order m) (t u : ℝ) :
    H o t u = Electron.H (lattice h) o t u := rfl

theorem ground_iff (h : Even (m+1)) :
    ground o t u v ↔ Electron.Ground (lattice h) o t u v := Iff.rfl

theorem ground_exists (m : ℕ) (h : Even (m+1)) (o : HalfFilled.Order m) (t u : ℝ) :
    ∃ v, ground o t u v :=
  Electron.ground_exists o (lattice h) t u

end Hubbard.Interface
