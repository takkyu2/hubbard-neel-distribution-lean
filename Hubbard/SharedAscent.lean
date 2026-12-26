module

public import Hubbard.CellTransport

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}
variable {ι : Type} {I J : Finset ι} {f g : ι → Vector} {w₀ w₁ : ι → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {q : Plane} {ℓ : ℝ}
open Weave LocalTurn.Tile
open XY hiding single energy term Near grid
variable {L s D n k j l K H : ℕ} {o y₀ z₀ i : Site L} {C A : ℝ} {R R' : Space (Site L)}
open Signal
variable {F : Site L → E} {t₀ : Signal.Index}

variable {B J₀ : Finset (Site L)} {ρ ζ α β ξ : ℝ}

variable {F₀ : Finset Plane} {D₀ : ℕ}

open Flux

variable {T U V : Rule} {he : Even (L+3)}

variable {W : Rule} {z₁ : Site L}



variable {X₀ Y₀ : Type} [DecidableEq X₀] {A₀ B₀ Z : Finset X₀} {D₁ : ι → Finset X₀}
  {q₀ : X₀ → Y₀} {τ υ : X₀ → X₀} {z₀ : X₀} {b₀ n₀ : ℕ}

/-- Saturate a label before the first edge and after each edge. Moving
within a label then never requires an extra induction step. -/
theorem patch_link (H : Flux.Patch A₀ B₀ J D₁ q₀ τ υ z₀ b₀ n₀ Z)
    (hz : z₀ ∈ A₀ \ B₀) (f : X₀ → Mark)
    (hs : ∀ u ∈ A₀ \ B₀, ∀ v ∈ A₀ \ B₀, beside τ υ u v → Link p h (f u) (f v) b)
    (hj : ∀ u ∈ A₀ \ B₀, ∀ v ∈ A₀ \ B₀,
      region J D₁ q₀ u = region J D₁ q₀ v → Link p h (f u) (f v) d) :
    ∀ x ∈ Z, Link p h (f z₀) (f x) (d+↑(b₀+n₀+b₀)*(b+d)) := by
  let P (i : ℕ) (x : X₀) := ∀ y ∈ A₀ \ B₀, region J D₁ q₀ x = region J D₁ q₀ y →
    Link p h (f z₀) (f y) (d+(i:ℝ)*(b+d))
  have h₀ : P 0 z₀ := by
    intro y hy he
    simpa only [Nat.cast_zero,zero_mul,add_zero] using hj z₀ hz y hy he
  have he : ∀ i < b₀+n₀+b₀, ∀ u ∈ A₀ \ B₀, ∀ v ∈ A₀ \ B₀,
      beside τ υ u v → P i u → P (i+1) v := by
    intro i _ u hu v hv he hi y hy hy'
    exact (((hi u hu rfl).trans (hs _ hu _ hv he)).trans (hj _ hv _ hy hy')).mono
      (by push_cast;exact le_of_eq (by ring))
  have hq : ∀ i ≤ b₀+n₀+b₀, ∀ u ∈ A₀ \ B₀, ∀ v ∈ A₀ \ B₀,
      region J D₁ q₀ u = region J D₁ q₀ v → P i u → P i v :=
    fun _ _ _ _ _ _ hab ha y hy hy' => ha y hy (hab.trans hy')
  exact fun x hx => H.propagate (P:=P) hz h₀ he hq x hx x (H.safe hx) rfl



variable {Y₁ : Type} {rank : ι → ℕ} {q₁ : Site L → Y₁} {D₂ : ι → Finset (Site L)}

/-- Equal labels admit a common ascent up to either the top or
the last level strictly below the first shared obstruction. -/
theorem shared_level (hlo : k ≤ l) (hr : ∀ i ∈ J, k < rank i ∧ rank i ≤ l)
    (hd : ∀ j ∈ J, ∀ u ∈ D₂ j, ∀ v ∈ D₂ j, Flux.Near (2^rank j) u v)
    (he : region J D₂ q₁ o = region J D₂ q₁ y₀)
    (hc : q₁ o = q₁ y₀ → Flux.Near (2^l) o y₀) :
    ∃ a, k ≤ a ∧ a ≤ l ∧ Flux.Near (2*2^a) o y₀ ∧
      (∀ i ∈ traceAt J D₂ o, a < rank i) ∧ (∀ i ∈ traceAt J D₂ y₀, a < rank i) := by
  obtain ⟨h₁,h₂⟩ := region_eq.mp he
  rw [← h₁]
  by_cases hn : (traceAt J D₂ o).Nonempty
  · obtain ⟨i,hi,hmin⟩ := exists_min_image _ rank hn
    obtain ⟨hj,hu⟩ := (mem_traceAt i).mp hi
    have hv := ((mem_traceAt i).mp (h₁ ▸ hi : i ∈ traceAt J D₂ y₀)).2
    obtain ⟨hs,ht⟩ := hr _ hj
    have hq : ∀ z ∈ traceAt J D₂ o, rank i-1 < rank z :=
      fun z hz => lt_of_lt_of_le (by omega) (hmin _ hz)
    refine ⟨rank i-1,by omega,by omega,?_,hq,hq⟩
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ rank i)]
    exact hd i hj _ hu _ hv
  have hq : ∀ i ∈ traceAt J D₂ o, l < rank i := fun i hi => (hn ⟨i,hi⟩).elim
  exact ⟨l,hlo,le_rfl,(hc (h₂.resolve_left hn)).mono (by omega),hq,hq⟩


end Hubbard.Compass
