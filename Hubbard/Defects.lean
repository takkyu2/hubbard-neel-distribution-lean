module

public import Hubbard.Windows
public import Hubbard.OperatorNorm

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

variable {G : Lattice X} {o : Ordering X} {t u : ℝ} {ψ : Ket X}

theorem Ground.nonpos (h : Ground G o t u ψ) : energy G o t u ψ ≤ 0 := by
  let σ : Config (Mode X) := fun i => i.2
  let φ : Ket X := fun τ => if τ = σ then 1 else 0
  have hn : mass φ = 1 := by simp [φ,mass,apply_ite (fun z : ℂ => ‖z‖),ite_pow]
  have hh : Half o φ := by
    apply (half_iff _ _).mpr
    intro τ hτ
    have he : τ = σ := by simpa [φ] using hτ
    subst τ
    simp [σ,total,count]
  have hb (i j : X) (hij : i ≠ j) (s : Bool) :
      (bilinear o i s j s *ᵥ φ) σ = 0 := by
    rw [bilinear,create,destroy,← Matrix.mulVec_mulVec,c_action,c_action]
    cases s <;> simp [σ,hij.symm]
  refine (h.2.2 φ hn hh).trans_eq ?_
  have hh' : (hopping G o *ᵥ φ) σ = 0 := by
    simp only [hopping,link,Matrix.sum_mulVec,Finset.sum_apply,Matrix.add_mulVec,Pi.add_apply]
    simp [hb _ _ (G.ne _ _),hb _ _ (G.next_ne _ _)]
  have hd : (doublons o *ᵥ φ) σ = 0 := by
    simp [doublons,Matrix.sum_mulVec,Finset.sum_apply,← Matrix.mulVec_mulVec,n_eq,number_action,σ]
  have he : (H G o t u *ᵥ φ) σ = 0 := by
    rw [H,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Pi.add_apply,
      Pi.smul_apply,Pi.smul_apply,hd,hh']
    simp
  rw [energy,ev,Finset.sum_eq_single σ _ (by simp),he]
  · simp
  · intro τ _ hτ
    simp [φ,hτ]

end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

def bad (i : X) : Operator X := read (fun σ => defect σ i)
def good (i : X) : Operator X := 1 - bad i

variable (o : Ordering X)

theorem bad_action (i : X) (ψ : Ket X) (σ : Config (Mode X)) :
    (bad i *ᵥ ψ) σ = (defect σ i:ℂ) * ψ σ := read_action _ _ _

theorem bad_eq (i : X) : bad i = 1 - (n o i true + n o i false) + (2:ℂ) • (n o i true * n o i false) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  simp only [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← Matrix.mulVec_mulVec,n_eq,
    number_action,bad_action,defect]
  cases σ (i,true) <;> cases σ (i,false) <;> simp
  ring

theorem sum_bad :
    ∑ i : X, bad i = size X • (1 : Operator X) - (N o true + N o false) + (2:ℂ) • doublons o := by
  simp only [bad_eq o,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,← Finset.smul_sum,N,doublons,size,Nat.cast_smul_eq_nsmul]

theorem Half.defect_total {ψ : Ket X} (hh : Half o ψ) (hn : mass ψ = 1) :
    ∑ i, ev ψ (bad i) = 2 * ev ψ (doublons o) := by
  rw [← ev_sum,sum_bad o,ev_add,ev_sub,ev_smul,ev_one,ev_smul,hn,Gate.ev_eigen hh hn]
  simp

theorem energy_eq (G : Lattice X) (t u : ℝ) (ψ : Ket X) :
    energy G o t u ψ = -t * (ev ψ (hopping G o)).re + u * (ev ψ (doublons o)).re := by
  rw [energy,H,ev_add,ev_smul,ev_smul]
  simp

end Hubbard.Electron

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

namespace Sample
open XY.Square
variable (s : Sample)


theorem loss_eq : s.loss = 2 * (ev s.v (doublons s.o)).re / (Fintype.card s.sites:ℝ) := by
  have he := congrArg Complex.re (Half.defect_total s.o s.gs.2.1 s.gs.1)
  simp only [Complex.re_sum,bad,read_ev _ _ s.gs.1,Complex.ofReal_re,Complex.mul_re,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at he
  rw [loss,avg_switch,Window.avg_eq,he]

theorem loss_le : s.loss ≤ 16 * s.rate := by
  have he := Ground.nonpos s.gs
  rw [energy_eq] at he
  have ht := s.ht
  have hu := s.hu
  have hT := (Complex.re_le_norm (ev s.v (hopping s.G s.o))).trans
    ((Bound.unit s.gs.1 _).trans (Bound.hop s.o s.G))
  have hh := mul_le_mul_of_nonneg_left hT ht.le
  have hv : 0 < (Fintype.card s.sites:ℝ) := by positivity
  change -s.t * (ev s.v (hopping s.G s.o)).re +
    s.u * (ev s.v (doublons s.o)).re ≤ 0 at he
  rw [loss_eq,rate]
  field_simp
  linarith only [he,hh]

end Sample

theorem defects_vanish : DefectsVanish := by
  intro s hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hs.ratio.const_mul (16:ℝ)) (fun n => (s n).loss_nn) (fun n => (s n).loss_le)

theorem local_from_energy (hm : MinimumLimit) : LocalLimit := local_of_minimum defects_vanish hm

end Hubbard
