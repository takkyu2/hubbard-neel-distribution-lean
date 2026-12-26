module

public import Hubbard.Arbitrary

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
variable {X : Type} [Fintype X] {G : Lattice X} {o : Ordering X}
  {t u : ℝ} {v w : Ket X}

theorem Ground.any_attractive_singlet (h : Ground G o t (-u) w)
    (he : Even (Fintype.card X)) (hc : G.Connected) (ht : 0 < t) (hu : 0 < u)
    (m : Matching G) : Singlet o w := by
  obtain ⟨φ,V,hφ,hV,rfl⟩ := h.basis (spinOrder X)
  exact (hV.singlet _).mpr (hφ.attractive_singlet he hc ht hu m)

theorem Ground.any_attractive_unique (h : Ground G o t (-u) w)
    (he : Even (Fintype.card X)) (hc : G.Connected) (ht : 0 < t) (hu : 0 < u)
    (m : Matching G) {φ} (hφ : Ground G o t (-u) φ) : ∃ z : ℂ, φ = z • w := by
  obtain ⟨η,V,hη,hV,rfl⟩ := h.basis (spinOrder X)
  have hh := Gate.undo hV.gate φ
  obtain ⟨z,hz⟩ := hη.attractive_unique he hc ht hu m
    ((hV.ground (.refl G) t (-u) (Vᴴ *ᵥ φ)).mp (by rwa [hh]))
  rw [hz,Matrix.mulVec_smul] at hh
  exact ⟨z,hh.symm⟩

theorem Ground.any_transfer (h : Ground G o t u v) (h' : Ground G o t (-u) w)
    (he : Even (Fintype.card X)) (hc : G.Connected) (ht : 0 < t) (hu : 0 < u)
    (m : Matching G) (A : Operator X) :
    ev w A = ev v (act (Electron.shiba G o) A) := by
  have hg := (h.shiba_ground he (h.any_singlet he hc ht hu m)).1
  rw [hg.agree h' (hg.any_attractive_unique he hc ht hu m h'),ev_post]
  rfl

theorem Ground.any_condensate (h : Ground G o t u v) (h' : Ground G o t (-u) w)
    (he : Even (Fintype.card X)) (hc : G.Connected) (ht : 0 < t) (hu : 0 < u)
    (m : Matching G) : p o w = 2/3 * q G o v := by
  rw [p,h.any_transfer h' he hc ht hu m,(shiba_gate G _).act_mul,shiba_field_adj,shiba_field]
  exact (h.any_singlet he hc ht hu m).plus_minus G

theorem Ground.any_word (h : Ground G o t u v) (h' : Ground G o t (-u) w)
    (he : Even (Fintype.card X)) (hc : G.Connected) (ht : 0 < t) (hu : 0 < u)
    (m : Matching G) (as : List (ℝ × ℝ × ℝ)) :
    ev w (as.map (pseudoAlong G o)).prod = ev v (as.map (along G o)).prod := by
  rw [h.any_transfer h' he hc ht hu m]
  apply congrArg (ev v)
  induction as with
  | nil => exact (shiba_gate G o).one
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,(shiba_gate G o).act_mul,ih,shiba_along,
      List.map_cons,List.prod_cons]

end Hubbard.Electron
