module

public import Hubbard.MatchedTransfer

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
variable {X : Type} [Fintype X] {G : Lattice X} {o : Ordering X}
  {t u : ℝ} {v w : Ket X}

/-- Expansion in the prescribed order, including the diagonal i = j. -/
theorem pair_expansion (o : Ordering X) (ψ : Ket X) :
    (p o ψ:ℂ) = ((Fintype.card X:ℂ)^2)⁻¹ *
      ∑ i, ∑ j, ev ψ ((Delta o i)ᴴ * Delta o j) := by
  rw [p,← ev_real (Matrix.isHermitian_conjTranspose_mul_self _) ψ]
  simp only [field,average,size,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,
    star_inv₀,star_natCast,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum,
    ev_smul,ev_sum]
  rw [← Finset.mul_sum,← mul_assoc,← pow_two,inv_pow,Finset.sum_comm]

/-- The length-two torus. Each site has one neighbour along each axis.
Summing both positive links and their adjoints counts each unoriented edge twice. -/
abbrev TwoSites := Bool × Bool

def twoBox : Lattice TwoSites where
  next i a := if a then (i.1,!i.2) else (!i.1,i.2)
  sign i := if i.1 = i.2 then 1 else -1
  unit := by rintro ⟨_ | _, _ | _⟩ <;> norm_num
  opposite := by rintro ⟨_ | _, _ | _⟩ (_ | _) <;> norm_num

theorem two_even : Even (Fintype.card TwoSites) := by
  simp [TwoSites]
  exact ⟨2,rfl⟩

theorem two_connected : twoBox.Connected := by
  rintro P h ⟨x,y⟩ hi ⟨s,t⟩
  have hx : P (s,y) := by
    have hh : P (!x,y) := h _ false hi
    cases x <;> cases s <;> first | exact hi | exact hh
  have hy : P (s,!y) := h _ true hx
  cases y <;> cases t <;> first | exact hx | exact hy

def twoMatching : Matching twoBox := by
  let p : TwoSites → TwoSites := fun i => (!i.1,i.2)
  have hp : Function.Involutive p := by intro i; simp [p]
  exact ⟨⟨p,p,hp,hp⟩,hp,fun i => twoBox.opposite i false⟩

/-- One copy of each of the four unoriented bonds, in both spin channels. -/
def squareFourBonds (o : Ordering TwoSites) :=
  ∑ b : Bool, ((∑ s, link o (false,b) (true,b) s) + ∑ s, link o (b,false) (b,true) s)

theorem link_exchange (o : Ordering X) (i j : X) (s : Bool) :
    link o j i s = link o i j s := add_comm _ _

private theorem two_directions {A : Type} [AddCommMonoid A]
    (f : TwoSites → TwoSites → A) (hs : ∀ i j, f j i = f i j) :
    (∑ i, ∑ a, f i (twoBox.next i a)) =
      let h := ∑ b : Bool, (f (false,b) (true,b) + f (b,false) (b,true))
      h+h := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,twoBox,Bool.not_true,
    Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
  simp only [hs (false,true) (true,true),hs (false,false) (true,false),
    hs (true,false) (true,true),hs (false,false) (false,true)]
  ac_rfl

theorem hopping_two (o : Ordering TwoSites) :
    hopping twoBox o = (2:ℂ) • squareFourBonds o := by
  rw [show (2:ℂ) = 1+1 by norm_num,add_smul,one_smul]
  exact two_directions (fun i j => ∑ s, link o i j s)
    (fun i j => Finset.sum_congr rfl (fun s _ => link_exchange o i j s))

/-- If each unoriented bond is to occur only once, use half the
coefficient in the positive-direction torus convention. -/
theorem single_bonds (o : Ordering TwoSites) (t u : ℝ) :
    H twoBox o (t/2) u = (-(t:ℂ)) • squareFourBonds o + (u:ℂ) • doublons o := by
  rw [H,hopping_two,smul_smul,Complex.ofReal_div,Complex.ofReal_ofNat,
    show -((t:ℂ)/2)*2 = -(t:ℂ) by ring]

/-- Exists separately at either sign, for either normalization of the hopping. -/
theorem two_realized (o : Ordering TwoSites) (t u : ℝ) :
    ∃ v, Ground twoBox o t u v := ground_exists o _ _ _

theorem two_condensate {o : Ordering TwoSites} {v w : Ket TwoSites}
    (ht : 0 < t) (hu : 0 < u) (h : Ground twoBox o t u v) (h' : Ground twoBox o t (-u) w) :
    p o w = 2/3 * q twoBox o v :=
  h.any_condensate h' two_even two_connected ht hu twoMatching

theorem four_bonds_condensate {o : Ordering TwoSites} {v w : Ket TwoSites}
    (ht : 0 < t) (hu : 0 < u) (h : Ground twoBox o (t/2) u v)
    (h' : Ground twoBox o (t/2) (-u) w) : p o w = 2/3 * q twoBox o v :=
  two_condensate (half_pos ht) hu h h'

end Hubbard.Electron
