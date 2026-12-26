module

public import Hubbard.EnergyDensity

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Control
variable (G : Lattice X)

theorem local_down (i : X) :
    act (localGate G i) (flag (i,false)) = good i := by
  have he : flag (i,false) * localGate G i = localGate G i * good i := by
    apply Matrix.ext_iff_mulVec.mpr
    intro ψ
    funext σ
    simp only [localGate,switch,toggle,flag,← Matrix.mulVec_mulVec,Matrix.add_mulVec,
      Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,number_action,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ladder_apply,good_action]
    cases a : σ (i,true) <;> cases b : σ (i,false) <;> simp [defect,a,b]
  rw [act,mul_assoc,he,← mul_assoc,show _ = (1 : Operator X) from local_unit G i,one_mul]

theorem flag_foreign {i j : X} (h : i ≠ j) (s : Bool) :
    Commute (flag (i,s)) (localGate G j) :=
  (foreign G h s true).mul_left (foreign G h s false)

theorem good_foreign {i j : X} (h : i ≠ j) :
    Commute (good i) (localGate G j) := by
  have hh (s : Bool) : Commute (n (siteOrder X) i s) (localGate G j) := by
    rw [n_eq]
    exact flag_foreign G h s
  rw [good,bad_eq (siteOrder X)]
  exact (Commute.one_left _).sub_left
    (((Commute.one_left _).sub_left ((hh true).add_left (hh false))).add_left
      (((hh true).mul_left (hh false)).smul_left _))

theorem expanded :
    ∃ V, Decode G (siteOrder X) V ∧ ∀ i, act V (flag (i,false)) = good i := by
  obtain ⟨V,hv,ha⟩ := pack_gates (localGate G) (local_unit G) Finset.univ
  have hl (i) : act V (ladder (up X i) true) = liftPlus G (siteOrder X) i := by
    change act V (ladder (i,true) true) = _
    rw [ha i _ ?_,ite_eq_left (Finset.mem_univ _),local_action]
    intro j hj
    have hf := foreign G (Ne.symm hj)
    rw [local_action,lift_site]
    exact ⟨hf _ _,(hf _ _).mul_left ((hf _ _).add_left ((hf _ _).smul_left _))⟩
  refine ⟨V,⟨hv,?_⟩,?_⟩
  · intro i b
    cases b
    · change act _ (ladder _ (!true)) = (liftPlus G (siteOrder X) i)ᴴ
      rw [← ladder_adj,act_adj,hl]
    exact hl i
  intro i
  rw [ha i _ ?_,ite_eq_left (Finset.mem_univ _),local_down]
  intro j hj
  rw [local_down]
  exact ⟨flag_foreign G hj.symm _,good_foreign G hj.symm⟩

end Control
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Control

def pad (χ : Wave X) : Ket X := fun v =>
  if (fun i => v (i,false)) = (fun _ => true) then χ (fun i => v (i,true)) else 0

theorem pad_duo (χ : Wave X) (σ τ : Config X) :
    pad χ (duo σ τ) = if τ = (fun _ => true) then χ σ else 0 := rfl

theorem mass_pad (χ : Wave X) : mass (pad χ) = mass χ := by
  rw [mass,← (duoEquiv X).sum_comp,Fintype.sum_prod_type]
  change (∑ σ, ∑ τ, ‖pad χ (duo σ τ)‖^2) = _
  simp [pad_duo,apply_ite (fun z : ℂ => ‖z‖),ite_pow,mass]

theorem pad_down (χ : Wave X) (i : X) : flag (i,false) *ᵥ pad χ = pad χ := by
  apply coeff_injective
  ext σ τ : 1
  rw [coeff_apply,coeff_apply,flag,number_action,pad_duo]
  by_cases h : τ = fun _ => true
  · subst τ
    simp [duo]
  simp [h]

theorem pad_letter (χ : Wave X) (i : X) (b : Bool) :
    ladder (up X i) b *ᵥ pad χ = pad (ladder i b *ᵥ χ) := by
  apply coeff_injective
  ext σ τ : 1
  rw [coeff_apply,coeff_apply,pad_duo]
  change (ladder (i,true) b *ᵥ pad χ) (duo σ τ) = _
  rw [ladder_apply,duo_up,pad_duo,ladder_apply]
  simp [duo]
  split_ifs <;> rfl

theorem pad_word (χ : Wave X) (w : Word X) :
    wordOp (relabel (up X) w) *ᵥ pad χ = pad (wordOp w *ᵥ χ) := by
  induction w with
  | nil => simp [wordOp,relabel]
  | cons h w ih =>
    change (ladder (up X h.1) h.2 * wordOp (relabel (up X) w)) *ᵥ pad χ =
      pad ((ladder h.1 h.2 * wordOp w) *ᵥ χ)
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ih,pad_letter]

theorem pad_moments (χ : Wave X) : Axis.Moments (up X) (pad χ) = pureMoments χ := by
  funext w
  rw [Axis.Moments,pureMoments,ev,pad_word,← (duoEquiv X).sum_comp,Fintype.sum_prod_type]
  change (∑ σ, ∑ τ, conj (pad χ (duo σ τ)) * pad (wordOp w *ᵥ χ) (duo σ τ)) = _
  simp [pad_duo,apply_ite (conj : ℂ → ℂ),ite_mul,pureMoments,ev]

end Control
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Control

theorem include_spin (G : Lattice X) (o : Ordering X) (χ : Wave X) :
    ∃ (φ : Ket X) (W : Operator X), Exchange.Single φ ∧ mass φ = mass χ ∧
      Decode G o W ∧ W *ᵥ φ = pad χ := by
  obtain ⟨V,hV,hd⟩ := expanded G
  obtain ⟨U,hU⟩ := moved (siteOrder X) o (Equiv.refl X)
  let W := V * U
  have hw : Decode G o W := by
    refine ⟨hV.unit.mul hU.gate,fun i b => ?_⟩
    rw [show W = V * U from rfl,act_chain,hV.letters]
    cases b <;> simp [liftLetter,act_adj,hU.lift]
  have hk (i : X) : act W (flag (i,false)) = good i := by
    rw [show W = V * U from rfl,act_chain,hd,good,act_sub,hU.gate.one]
    exact congrArg ((1:Operator X) - ·) (hU.bad i)
  let φ := Wᴴ *ᵥ pad χ
  have hs : W *ᵥ φ = pad χ := Gate.undo hw.unit _
  refine ⟨φ,W,?_,(act_norm hw.unit.adj _).trans (mass_pad χ),hw,hs⟩
  intro i
  have hb : good i *ᵥ φ = φ := by
    rw [← hk,act,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hs,pad_down]
  rw [good,Matrix.sub_mulVec,Matrix.one_mulVec] at hb
  exact sub_eq_self.mp hb

end Control
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


open XY.Square Exchange

theorem Control.pad_exchange (χ : Wave X) (i j : X) :
    (ev (Control.pad χ) (Torus.exchange (up X i) (up X j))).re =
      (ev χ (Torus.exchange i j)).re := by
  have he : pair (pureMoments (Control.pad χ)) (up X i) (up X j) =
      pair (pureMoments χ) i j := by
    change pair (Axis.Moments (up X) (Control.pad χ)) i j = _
    rw [Control.pad_moments]
  have hp (i : X) : pair (pureMoments (Control.pad χ)) (up X i) (up X i) =
      pair (pureMoments χ) i i := by
    change pair (Axis.Moments (up X) (Control.pad χ)) i i = _
    rw [Control.pad_moments]
  have hj : joint (pureMoments (Control.pad χ)) (up X i) (up X j) =
      joint (pureMoments χ) i j := by
    change joint (Axis.Moments (up X) (Control.pad χ)) i j = _
    rw [Control.pad_moments]
  rw [Torus.exchange_form,Torus.exchange_form,Control.mass_pad,he,hp,hp,hj]

variable {L : ℕ}

theorem Control.pad_energy {χ : Wave (Site L)} (hn : mass χ = 1) :
    heisEnergy (Box.mean (Control.pad χ)) = Torus.heisForm χ / XY.volume L := by
  rw [eq_div_iff (volume_pos _).ne',mul_comm,Box.energy _ ((Control.mass_pad _).trans hn)]
  simp only [Torus.heisForm,Torus.heis,ev_sum,Complex.re_sum,Control.pad_exchange]

theorem Exchange.trial (he : Even (L+3)) (o : Ordering (Site L)) :
    ∃ φ : Ket (Site L), mass φ = 1 ∧ Single φ ∧
      gain (squareBox he) o φ = XY.volume L * (2 - 4 * Torus.heisMinimum L) := by
  obtain ⟨χ,hn,heq,_⟩ := Torus.heis_ground he
  obtain ⟨φ,V,hs,hm,hd,hφ⟩ := Control.include_spin (squareBox he) o χ
  have hv := hm.trans hn
  refine ⟨φ,hv,hs,?_⟩
  rw [single_gain he o hv hs hd,hφ,Control.pad_energy hn,heq]

end Hubbard.Electron
