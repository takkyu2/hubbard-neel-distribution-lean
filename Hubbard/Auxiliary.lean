module

public import Hubbard.Axis
public import Hubbard.Decode

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

variable {G : Lattice X} {o : Ordering X} {V : Operator X} {ψ : Ket X}

theorem shiba_totalMinus (G : Lattice X) (o : Ordering X) :
    act (shiba G o) (TotalMinus o) = etaMinus G o := by
  simp only [TotalMinus,minus,bilinear,create,destroy,act_sum,(shiba_gate G o).act_mul,
    shiba_dn,shiba_up,Bool.not_true,Matrix.smul_mul,etaMinus,Delta]

theorem Decode.collect (h : Decode G o V) :
    act V (Axis.T (up X) true) = TotalPlus o + (etaMinus G o)ᴴ := by
  simp only [Axis.T,act_sum,h.letters,liftLetter,ite_true,liftPlus,Finset.sum_add_distrib,
    TotalPlus,etaMinus,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal]

theorem Decode.singlet (h : Decode G o V) (hs : Singlet o ψ)
    (ht : Singlet o (shiba G o *ᵥ ψ)) : Axis.singlet (up X) (V *ᵥ ψ) := by
  have he (U A : Operator X) (hU : IsGate U) :
      A *ᵥ (U *ᵥ ψ) = 0 ↔ act U A *ᵥ ψ = 0 := by
    simpa only [zero_smul] using Gate.eigen hU A ψ 0
  have h1 := (he _ _ (shiba_gate G o)).mp ht.1
  have h2 := (he _ _ (shiba_gate G o)).mp ht.2
  rw [← adj_TotalMinus,act_adj,shiba_totalMinus] at h1
  rw [shiba_totalMinus] at h2
  intro b
  rw [he _ _ h.unit]
  cases b
  · have hx : Axis.T (up X) false = (Axis.T (up X) true)ᴴ := (Axis.T_adj (up X) true).symm
    rw [hx,act_adj,h.collect,Matrix.conjTranspose_add,adj_TotalPlus,
      Matrix.conjTranspose_conjTranspose,Matrix.add_mulVec,hs.2,h2,add_zero]
  rw [h.collect,Matrix.add_mulVec,hs.1,h1,add_zero]

theorem Decode.ground_singlet {t u : ℝ} (h : Decode G (spinOrder X) V)
    (hg : Ground G (spinOrder X) t u ψ) (he : Even (Fintype.card X))
    (hc : G.Connected) (ht : 0 < t) (hu : 0 < u) (m : Matching G) :
    Axis.singlet (up X) (V *ᵥ ψ) := by
  have hs := hg.repulsive_singlet he hc ht hu m
  exact h.singlet hs ((hg.shiba_ground he hs).1.attractive_singlet he hc ht hu m)

end Hubbard.Electron
