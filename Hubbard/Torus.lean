module

public import Hubbard.Gauge

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

namespace Torus

variable {L : ℕ}

/-- The square torus in XY is indexed by L = side - 3, so all even sides ≥ 4 occur. -/
def sign (x : Site L) := stagger (liftSite L x)

theorem sign_sq (x : Site L) : sign x * sign x = 1 := stagger_unit _

theorem sign_abs (x : Site L) : |sign x| = 1 := stagger_abs _

theorem sign_norm (x : Site L) : ‖(sign x : ℂ)‖ = 1 := ε_norm _

theorem parity (h : Even (L+3)) (x y : Cell) (he : project L x = project L y) :
    stagger x = stagger y := by
  have hh (a b : ℤ) (ha : (a : Coord L) = (b : Coord L)) :
      ∃ r : ℤ, a = (L+3 : ℕ) • r + b := by
    obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) (L+3)).mp
      (by rw [Int.cast_sub,ha,sub_self])
    exact ⟨r,by rw [nsmul_eq_mul,← hr,sub_add_cancel]⟩
  obtain ⟨a,ha⟩ := hh x.1 y.1 (congrArg Prod.fst he)
  obtain ⟨b,hb⟩ := hh x.2 y.2 (congrArg Prod.snd he)
  have hx : x = (L+3) • (a,b) + y := Prod.ext ha hb
  rw [hx]
  obtain ⟨r,hr⟩ := h
  rw [hr,add_smul,stagger_add,stagger_add,stagger_unit,one_mul]

theorem sign_project (h : Even (L+3)) (x : Cell) : sign (project L x) = stagger x :=
  parity h _ _ (by simp [project,liftSite])

theorem sign_add (h : Even (L+3)) (x y : Site L) : sign (x+y) = sign x * sign y := by
  have he := sign_project h (liftSite L x + liftSite L y)
  rw [project_add,stagger_add] at he
  have hl (i : Site L) : project L (liftSite L i) = i := by simp [project,liftSite]
  rwa [hl,hl] at he

theorem sign_step (h : Even (L+3)) (x : Site L) (a : Bool) :
    sign (x + project L (step a)) = -sign x := by
  rw [sign_add h,sign_project h,stagger_step,mul_neg_one]

theorem sign_bond (h : Even (L+3)) (x : Site L) (a : Bool) :
    sign x * sign (x + project L (step a)) = -1 := by
  rw [sign_step h,mul_neg,sign_sq]

def switch (ψ : Wave (Site L)) := phased (fun x => (sign x : ℂ)) ψ

theorem switch_mass (ψ : Wave (Site L)) : mass (switch ψ) = mass ψ := by
  simp only [mass,switch,phased,norm_mul,wavePhase_norm _ sign_norm,one_mul]

theorem switch_twice (ψ : Wave (Site L)) : switch (switch ψ) = ψ := by
  funext σ
  simp only [switch,phased,← mul_assoc,wavePhase,← Finset.prod_mul_distrib]
  have he (x : Site L) : (if σ x then (sign x : ℂ) else 1) *
      (if σ x then (sign x : ℂ) else 1) = 1 := by
    cases σ x <;> simp [← Complex.ofReal_mul,sign_sq]
  simp [he]

theorem switch_pair (ψ : Wave (Site L)) (x y : Site L) :
    pair (pureMoments (switch ψ)) x y = sign x * sign y * pair (pureMoments ψ) x y := by
  rw [switch,← phase_moments _ sign_norm]
  simp [pair,rotate,wordPhase,Complex.mul_re]

theorem switch_joint (ψ : Wave (Site L)) (x y : Site L) :
    joint (pureMoments (switch ψ)) x y = joint (pureMoments ψ) x y := by
  rw [switch,← phase_moments _ sign_norm]
  simp only [joint,rotate,wordPhase,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,
    one_mul,mul_one,Bool.false_eq_true,ite_true,ite_false,Complex.conj_ofReal,← Complex.ofReal_mul,
    sign_sq,Complex.ofReal_one]

end Torus
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

namespace Torus
variable {L : ℕ}

def exchange {X : Type} [Fintype X] (i j : X) : Op X :=
  (1/2 : ℂ) • (hop i j + (hop i j)ᴴ) + spinZ i * spinZ j

def heis (L : ℕ) : Op (Site L) :=
  ∑ x, ∑ a, exchange x (x + project L (step a))

def heisForm (ψ : Wave (Site L)) : ℝ := (ev ψ (heis L)).re

def heisMinimum (L : ℕ) : ℝ :=
  sInf {r | ∃ ψ : Wave (Site L), mass ψ = 1 ∧ r = heisForm ψ / XY.volume L}

theorem exchange_form {X : Type} [Fintype X] (ψ : Wave X) (i j : X) :
    (ev ψ (exchange i j)).re = pair (pureMoments ψ) i j + joint (pureMoments ψ) i j -
      (pair (pureMoments ψ) i i + pair (pureMoments ψ) j j) / 2 + mass ψ / 4 := by
  simp only [exchange,pair,joint,pureMoments,hop_word,joint_word,spinZ,sub_mul,mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,ev_add,ev_sub,ev_smul,ev_adjoint,ev_one]
  simp [Complex.mul_re]
  ring

theorem heis_sum (ψ : Wave (Site L)) :
    heisForm ψ =
      (∑ x, ((∑ a, pair (pureMoments ψ) x (x+project L (step a))) - 2 * pair (pureMoments ψ) x x))
      + countPairs L (pureMoments ψ) + XY.volume L * (mass ψ / 2) := by
  let m := pureMoments ψ
  let q (x : Site L) := pair m x x
  have he (a : Bool) : ∑ x : Site L, q (x + project L (step a)) = ∑ x, q x :=
    Equiv.sum_comp (Equiv.addRight _) q
  have ha (a : Bool) : ∑ x : Site L, pair m (x + project L (step a)) (x + project L (step a)) =
      ∑ x, pair m x x := he a
  unfold m at ha
  simp only [heisForm,heis,ev_sum,Complex.re_sum,exchange_form]
  simp only [Fintype.sum_bool,countPairs,Fintype.card_bool,Nat.cast_ofNat,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,XY.volume,ha]
  ring

theorem box_gauge (hl : Even (L+3)) (ψ : Wave (Site L)) :
    heisForm ψ = Square.energy (1/2) 1 2 L (switch ψ) + XY.volume L * (mass ψ/2) := by
  rw [heis_sum,← Square.total_pure,Square.total,XY.total]
  simp only [countPairs,switch_joint,switch_pair,sign_bond hl,sign_sq,neg_one_mul,one_mul,Finset.sum_neg_distrib]
  norm_num

theorem heis_ground (hl : Even (L+3)) :
    ∃ ψ : Wave (Site L), mass ψ = 1 ∧ heisForm ψ / XY.volume L = heisMinimum L ∧
      heisMinimum L = -Square.boxPressure (1/2) 1 2 L + 1/2 := by
  obtain ⟨φ,h⟩ := Square.exists_ground (1/2) 1 2 L
  let ψ := switch φ
  have hψ : mass ψ = 1 := (switch_mass _).trans h.1
  have he : heisForm ψ = Square.energy (1/2) 1 2 L φ + XY.volume L * (1/2) := by
    rw [box_gauge hl,hψ,switch_twice]
  have hm : heisMinimum L = heisForm ψ / XY.volume L := by
    apply IsLeast.csInf_eq
    refine ⟨⟨ψ,hψ,rfl⟩,?_⟩
    rintro _ ⟨η,hh,rfl⟩
    rw [he, box_gauge hl,hh]
    exact div_le_div_of_nonneg_right
      (add_le_add_left (h.2 _ ((switch_mass η).trans hh)) _) (volume_pos _).le
  refine ⟨ψ,hψ,hm.symm,?_⟩
  rw [hm,he,h.pressure,add_div,mul_div_cancel_left₀ _ (volume_pos _).ne']
  ring

theorem heis_limit {N : ℕ → ℕ} (ht : Tendsto N atTop atTop) (he : ∀ n, Even (N n+3)) :
    Tendsto (fun n => heisMinimum (N n)) atTop (𝓝 eStar) := by
  have h := ((box_pressure_limit (1/2) 1 2).comp ht).neg.add_const (1/2)
  exact h.congr fun n => (heis_ground (he n)).choose_spec.2.2.symm

end Torus
end Hubbard
