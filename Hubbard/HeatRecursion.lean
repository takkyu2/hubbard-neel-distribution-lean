module

public import Hubbard.FreeIntervals

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
open Mask
variable {o} {G : Lattice X} {d m n : ℕ}

variable {b b' c : ℝ}

open ChargeFlow Support
variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {Y Ω : Finset (Site L)} {V : Operator (Site L)} {p : Site L}
local notation "Λ" => squareBox he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Operator (Site L) →L[ℝ] E} {T r e R J : ℝ} {q : ℕ}

variable {δ : ℝ}

variable {a : Bond L} {x₀ y₀ : Site L}

open Set
variable {N : ℕ} {u P : ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] E}
local notation "H₀" => K he ω r e
local notation "Hs" => spinGenerator he ω

variable {v t : ℝ} {f g : ℝ → E}

variable {U : Operator (Site L)} {l j₀ : ℕ}
  {F : ℝ → Operator (Site L) →L[ℝ] Operator (Site L) →L[ℝ] E}

open scoped ComplexOrder
variable {s₀ t₀ : ℝ}
  {Ψ : Operator (Site L) →L[ℝ] E}

variable {ξ : ℝ} {D : Operator (Site L)}

variable {M : ℕ}

variable {Gm : ℝ → Operator (Site L)}

variable {α β : ℝ} {k : ℕ}
  {Live : ℕ → (Operator (Site L) →L[ℝ] E) → Prop}

variable {τ : Timing}



variable [CompleteSpace E]
local notation "Ωq" => Halo.grow Y τ.depth

theorem Feasible.close_zero (h : Feasible he Y τ r β c) (hk : (H₀).PosSemidef)
    (hW : Available ω Ωq H₀ τ c (k+1) W) (hn : n < τ.depth) (hR : β ≤ R)
    (hs : ∀ W' : Operator (Site L) →L[ℝ] E, Available ω Ωq H₀ τ c k W' →
      Priced he ω Y n 0 1 (3*τ.depth) τ.jump R W')
    (hV : Circuit ω Λ (Halo.grow Y n) 0 V) : ‖W V‖ ≤ R := by
  obtain ⟨a,b,Φ,ha,hb,hΦ,hh,rfl⟩ := hW
  have hd := duration_pos (Halo.grow Y n)
  have ht := h.length n hn
  have hu : τ.drift ≤ b := by
    rw [Timing.after_step] at hb
    exact (le_add_of_nonneg_left (h.memory.time.trans (h.after_le _))).trans hb
  have hq := h.memory.size
  have hm := h.merge n hn _ ⟨hd.le,le_max_right _ _⟩
  refine le_trans (heat_terminal hk hΦ h.tail ((h.wait_le _).trans ha) ((h.after_le _).trans hb)
    (ht.trans hu) h.memory (h.base.trans hR) (h.full hR)
    (hm.mono (Halo.grow_mono Y (by omega)) hR) ?_ hV ?_) (h.diagonal n hn R hR)
  · intro s hst
    exact (hs _ (h.shift ha hb hΦ hh ⟨hst.1,hst.2.trans ht⟩)).narrow le_rfl le_rfl (by omega)
  intro z hz D hD
  exact hh.tilted hz (h.memory.time.trans ((h.wait_le _).trans ha)) ⟨hd.le,ht.trans hu⟩
    (Halo.grow_mono Y hn.le) hD



theorem Feasible.close_pulse (h : Feasible he Y τ r β c) (hk : (H₀).PosSemidef)
    (hu : k+1 ≤ 3*τ.depth) (hW : Available ω Ωq H₀ τ c (k+1) W) (hn : n < τ.depth) (hR : β ≤ R)
    (hs : Priced he ω Y n (d+1) 1 (3*τ.depth) τ.jump R W)
    (hB : ∀ W' : Operator (Site L) →L[ℝ] E, Available ω Ωq H₀ τ c k W' →
      ∀ B, Circuit ω Λ (Halo.grow Y n) d B → ‖W' B‖ ≤ R / τ.scale)
    (hV : Circuit ω Λ (Halo.grow Y n) (d+1) V) : ‖W V‖ ≤ R := by
  obtain ⟨a,b,Φ,ha,hb,hΦ,hh,rfl⟩ := hW
  obtain ⟨b,rfl⟩ : ∃ b', b = b'+τ.drift := ⟨b-τ.drift,(sub_add_cancel ..).symm⟩
  have hv := h.end_time hu
  have hm := h.merge n hn _ ⟨hv.1,hv.2.trans (le_max_left _ _)⟩
  have hb' := (add_le_add_iff_right τ.drift).mp ((τ.after_step k) ▸ hb :
    τ.after k + τ.drift ≤ b + τ.drift)
  have ha' : τ.wait + τ.before k ≤ a := (τ.before_step k).ge.trans ha
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<2) h.positive)
  refine le_trans (heat_pulse hk hΦ ha' ((add_le_add_left h.width _).trans ha')
    ((h.after_le k).trans hb') (h.wait_le k) h.tail h.memory (h.base.trans hR) (h.full hR)
    (hm.mono (Finset.Subset.refl _) hR) hs hV h.rate h.depth_cost (h.support _ hn)
    h.one h.decay h.short (h.short_cost _ hn) ?_) (h.step n hn R hR _ hv)
  intro x hx y hy _ B hC _ z hz D hD s hst
  have hg := Halo.grow_mono Y hn.le
  obtain ⟨W',hw,heq⟩ := h.attach hk ha hb' hΦ hh hD (hg hx) (hg hy) hz hst
  rw [← heq]
  exact hB W' hw _ hC


end Charge
end Hubbard.Electron
