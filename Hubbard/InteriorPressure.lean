module

public import Hubbard.SpreadWall

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Charge Electron.Exchange Transverse
namespace LocalTurn
variable {L : ℕ} (he : Even (L+3))
local notation "Γ" => squareBox he
local notation "Y" => Site L
local notation "ω" => spinOrder Y
variable {ψ : Ket (Site L)} {p r : ℝ} {C S : Finset (Bond L)}

variable {v a : Site L → ℝ} {m d : ℝ}

variable {I : Finset (Site L)}

variable {X : Type} [Fintype X] {f : X ↪ Site L} {V : Operator (Site L)}

variable {he} {s u : X → ℝ} {D : X → X → Bool → Prop}

theorem Chart.mem (g : Chart he I f s D) (x : X) : f x ∈ I := by
  rw [g.full]
  exact Finset.mem_map_of_mem _ (Finset.mem_univ x)

theorem Chart.card (g : Chart he I f s D) : I.card = Fintype.card X := by
  rw [g.full,Finset.card_map,Finset.card_univ]

theorem Chart.correction (g : Chart he I f s D) (hV : Decode Γ ω V) (x y : X) (b : Bool) :
    play (innerMap f) V (if D x y b then correction2 s x y else 0) =
      if f y = (squareBox he).next (f x) b then LocalTurn.correction he (f x) (f y) else 0 := by
  by_cases h : D x y b
  · have hx := play_end he hV f x
    have hy := play_end he hV f y
    rw [g.sign] at hx hy
    have hz (A B : Op X) :
        play (innerMap f) V (A-B) = play (innerMap f) V A - play (innerMap f) V B := by
      simp only [play,extend_sub,act_sub]
    rw [ite_eq_left h,ite_eq_left ((g.edge x y b).mp h),correction2,hz,play_add,hx,hy,
      play_exchange he hV]
    rfl
  rw [ite_eq_right h,ite_eq_right (mt (g.edge x y b).mpr h)]
  simp [play,act]

theorem Chart.core_eq (g : Chart he I f s D) (hV : Decode Γ ω V)
    (r : ℝ) (hv : ∀ x, v (f x) = u x) :
    core he Finset.univ I r v = play (innerMap f) V (interior s D r u) := by
  have hx (x : X) : play (innerMap f) V (endX (s x) x) = 1 + auxX he (f x) := by
    rw [← g.sign]
    exact play_end he hV f x
  rw [core,insideZ,spread_caps,g.full]
  simp only [interior,Finset.sum_map,hv,play_add,play_sum,play_smul,play_field he hV,hx,
    g.correction hV]

theorem Guarded.local_cost (h : Guarded he Finset.univ I r m d v a)
    (g : Chart he I f s D) (hv : ∀ x, v (f x) = u x) :
    |uniformP Γ r 1 v a -
      (pressure (bath he Finset.univ I r v a) + best (interior s D r u))| ≤
      tolerance (contact he Finset.univ I).card I.card m r d := by
  obtain ⟨V,hV⟩ := decode Γ ω
  rw [← box_uniform he]
  exact h.of_play hV g.mem (interior_adj s D r u) (g.core_eq hV r hv)

theorem tolerance_mono {c c' n n' : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (h : c ≤ c') (h' : n ≤ n') :
    tolerance c n m r d ≤ tolerance c' n' m r d := by
  unfold tolerance chargeCost totalCost cost defectRate
  have hc' := hc.trans h
  have hn' := hn.trans h'
  gcongr

theorem same_bath {w : Y → ℝ} (S : Finset (Bond L)) (a : Y → ℝ)
    (h : ∀ i, i ∉ I → v i = w i) :
    bath he S I r v a = bath he S I r w a := by
  have hh : awayField I v = awayField I w := by
    funext i
    unfold awayField
    split
    · rfl
    next hi => exact h i hi
  rw [bath,bath,hh]

def variation (s : X → ℝ) (D : X → X → Bool → Prop) (r : ℝ) (u z : X → ℝ) :=
  best (interior s D r u) - best (interior s D r z)

theorem Guarded.difference {w : Y → ℝ} {z : X → ℝ} {N : ℝ}
    (h : Guarded he Finset.univ I r m d v a) (k : Guarded he Finset.univ I r m d w a)
    (g : Chart he I f s D) (hn : (Fintype.card X:ℝ) ≤ N)
    (hv : ∀ x, v (f x) = u x) (hw : ∀ x, w (f x) = z x)
    (ho : ∀ i, i ∉ I → v i = w i) :
    |uniformP Γ r 1 v a - uniformP Γ r 1 w a - variation s D r u z| ≤
      2 * tolerance (N*4) N m r d := by
  have hv' := h.local_cost g hv
  have hw' := k.local_cost g hw
  have hI : (I.card:ℝ) ≤ N := by rw [g.card]; exact hn
  have hC : ((contact he Finset.univ I).card:ℝ) ≤ N*4 := by
    have hc : ((contact he Finset.univ I).card:ℝ) ≤ I.card*4 := by
      exact_mod_cast contact_le he Finset.univ I
    exact hc.trans (by gcongr)
  have ht := tolerance_mono (Nat.cast_nonneg _) (Nat.cast_nonneg _) h.size h.rate h.gap hC hI
  rw [same_bath (he:=he) (r:=r) _ a ho] at hv'
  unfold variation
  rw [abs_le] at hv' hw' ⊢
  constructor <;> linarith only [hv',hw',ht]

end LocalTurn
end Hubbard
