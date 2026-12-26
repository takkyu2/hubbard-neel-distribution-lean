module

public import Hubbard.Shield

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

variable {w b : Site L → ℝ} {N E : ℝ} {n : ℕ}

variable {he}

def screenCost (m E : ℝ) (n : ℕ) := 8*(n:ℝ)^2*(m+1088)*E + 72*(m+4096) + 4*m

theorem Shield.estimate (h : Shield he I b v w m N E) (hr : 0 < r) (hn : gap n*N^3 ≤ 1) :
    wallError Γ r 1 (scaled r v) (scaled r w) (fill (changes v w) m N r)
      (fill (outer he I) m N r) b (m*r^2) (1/N) n ≤ r^2 * screenCost m E n := by
  have hN := h.side
  have hm := h.bound
  have h₁ := mul_le_mul_of_nonneg_left h.energy
    (show 0 ≤ 8*(n:ℝ)^2*(m*r^2 + 1088*r^2) by positivity)
  have hg := gap_pos n
  have h₂ := mul_le_mul_of_nonneg_left (h.fills hr) (show 0 ≤ 4*gap n by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (h.l1 r) (show 0 ≤ 2*(1/N) by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hn (show 0 ≤ 72*(m+4096)*r^2 by positivity)
  rw [show 2*(1/N)*(N*(2*m*r^2)) = 4*m*r^2 by field_simp;ring] at h₃
  unfold power at h₂
  rw [wallError,div_one,screenCost]
  linarith only [h₁,h₂,h₃,h₄]

theorem Shield.remove (h : Shield he I b v w m N E) (hr : 0 < r) (hn : gap n*N^3 ≤ 1) :
    |Transverse.variation Γ r 1 (scaled r v) (scaled r w) (fill (outer he I) m N r) -
      Transverse.variation Γ r 1 (scaled r v) (scaled r w) 0| ≤ r^2 * screenCost m E n := by
  have hm := h.bound
  have hN := h.side
  have ht : changes w v = changes v w := by
    ext i
    simp [changes,ne_comm]
  have hp := h.swap.pins hr
  rw [ht] at hp
  refine (wall_change (four_square he) hr.le (by norm_num : (0:ℝ)<1) h.smooth
    (by positivity : 0 ≤ m*r^2) (fun e _ => scaled_le r (h.first _))
    (fun e _ => scaled_le r (h.second _)) (fill_nn _ hm hN hr) (fill_nn _ hm hN hr)
    ?_ ?_ (by positivity) (h.pins hr) hp n).trans (h.estimate hr hn)
  · intro i hi
    apply h.high
    intro heq
    simp [fill,changes,heq] at hi
  intro i hi
  exact h.low i (by_contra fun ho => hi (ite_eq_right ho))

def compareCost (m N E r : ℝ) (n : ℕ) :=
  screenCost m E n + 104 + 2*chargeCost (N*4) N (allowance m N)*r

theorem paid_cost (m E r : ℝ) (n : ℕ) (hN : 0 < N) :
    r^2 * screenCost m E n + 2 * tolerance (N*4) N (allowance m N) r (1/N) =
      r^2 * compareCost m N E r n := by
  rw [tolerance,compareCost,show 13*(N*4)*(1/N) = 52 by field_simp;ring]
  ring

variable {X : Type} [Fintype X] {f : X ↪ Site L}
  {s u z : X → ℝ} {D : X → X → Bool → Prop}

theorem Shield.compare (h : Shield he I b v w m N E) (hr : 0 < r) (hn : gap n*N^3 ≤ 1)
    (g : Chart he I f s D) (hv : ∀ x, v (f x) = u x) (hw : ∀ x, w (f x) = z x) :
    |Transverse.variation Γ r 1 (scaled r v) (scaled r w) 0 -
      variation s D r (scaled r u) (scaled r z)| ≤ r^2 * compareCost m N E r n := by
  have hc : (Fintype.card X:ℝ) ≤ N := by rw [← g.card]; exact h.size
  have ht := (h.guarded hr).difference (h.swap.guarded hr) g hc
    (u:=scaled r u) (z:=scaled r z) (fun x => by simp [scaled,hv])
    (fun x => by simp [scaled,hw]) (fun i hi => by simp [scaled,h.exterior i hi])
  have hx := h.remove hr hn
  unfold Transverse.variation at hx ⊢
  rw [← paid_cost m E r n h.side]
  rw [abs_le] at hx ht ⊢
  constructor <;> linarith only [hx,ht]

theorem Shield.reference {L' : ℕ} {he' : Even (L'+3)} {I' : Finset (Site L')}
    {f' : X ↪ Site L'} {b' v' w' : Site L' → ℝ}
    (h : Shield he I b v w m N E) (k : Shield he' I' b' v' w' m N E)
    (hr : 0 < r) (hn : gap n*N^3 ≤ 1)
    (g : Chart he I f s D) (g' : Chart he' I' f' s D)
    (hv : ∀ x, v (f x) = v' (f' x)) (hw : ∀ x, w (f x) = w' (f' x)) :
    |Transverse.variation Γ r 1 (scaled r v) (scaled r w) 0 -
      r^2 * refExcess he' v' w'| ≤
      r^2 * (2 * compareCost m N E r n + refCost L' m * r) := by
  have h₁ := h.compare hr hn g (u:=v' ∘ f') (z:=w' ∘ f') hv hw
  have h₂ := k.compare hr hn g' (u:=v' ∘ f') (z:=w' ∘ f') (fun _ => rfl) (fun _ => rfl)
  have h₃ := ref_change he' hr.le k.bound k.first k.second
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

end LocalTurn
end Hubbard
