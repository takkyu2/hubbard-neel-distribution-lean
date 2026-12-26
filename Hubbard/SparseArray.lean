module

public import Hubbard.VertexTally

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

variable {S : ℕ → Rule} {φ : ℕ → ℝ} {j₀ j₁ j₂ : ℕ}

variable {M₀ : Mesh} {X : Type} {W₀ : Finset X} {g₀ : X → Site L}
  {P₀ : Site L → Prop} {d₀ : ℕ}



/-- A small region of radius twice the array support, shared by the
two endpoints of a one-site displacement. -/
def Few (S : ℕ → Rule) (F₀ : Finset Plane) (C h : ℝ) (R : Space (Site L))
    (x : ℝ) (n j₀ j₁ : ℕ) (o : Site L) :=
  ∀ i, j₀ ≤ i → i ≤ j₁ → Hidden x (2^i)
    (fun y => Flux.Near (2*side n) o y → AtLevel S F₀ C h R i y)

def OpenAt (S : ℕ → Rule) (F₀ : Finset Plane) (C h : ℝ) (R : Space (Site L))
    (n j₀ j₁ : ℕ) (o : Site L) :=
  ∀ y, Flux.Near (2*side n) o y → Tower S F₀ C h R j₀ j₁ y

theorem width_side (hn : Large n) (hj : Between n j) :
    (model j).width ≤ side n := by
  apply (hj.width hn).trans
  rw [side,show n^170 = n*n^169 from pow_succ' n 169]
  exact Nat.mul_le_mul_right _ (le_trans (by norm_num) hn.hundred)

theorem near_vertex (hn : Large n) (hj : Between n j)
    (hy : Flux.Near 1 o y₀) (v : Net (model j).m) :
    Flux.Near (2*side n) o ((model j).loc y₀ v) := by
  have hw := width_side hn hj
  have ht : 0 < side n := one_le_pow₀ hn.one
  have hs : 0 < (model j).step := one_le_pow₀ (hj.large hn).one
  exact (hy.add (mesh_near y₀ hs v)).mono (by omega)



theorem Few.towers (H : Few S F₀ C h R x n j₀ j₁ o)
    (hn : Large n) (ht : TightLog n x) (hj : Between n j) (hl : side n ≤ L+3)
    (hr : j₀ ≤ k) (hs : j^98 = 2^k) (hb : j₁ < n) (hy : Flux.Near 1 o y₀) :
    ∃ E : Finset (Net (model j).m), E.card ≤ j^57 ∧
      ∀ v ∉ E, Tower S F₀ C h R k j₁ ((model j).loc y₀ v) := by
  let P := fun i z => Flux.Near (2*side n) o z → AtLevel S F₀ C h R i z
  let D := fun i => univ.filter fun v => ¬P i ((model j).loc y₀ v)
  refine ⟨(Icc k j₁).biUnion D,?_,?_⟩
  · have he (i) (hi : i ∈ Icc k j₁) : (D i).card ≤ n^56 := by
      obtain ⟨hx,hx'⟩ := mem_Icc.mp hi
      have h := (H i (hr.trans hx) hx').array hn ht hj.1
        (hs.le.trans (Nat.pow_le_pow_right (by norm_num) hx)) ((width_side hn hj).trans hl) y₀
      convert h using 1
      congr 1
      ext
      simp only [D,P,mem_filter]
    have hx : (Icc k j₁).card ≤ n := by rw [Nat.card_Icc];omega
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ _ he).trans
    rw [smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hx).trans ((pow_succ' n 56).symm.le.trans
      (Nat.pow_le_pow_left hj.1 _))
  intro v hv i hi hi'
  by_contra hh
  exact hv (mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨hi,hi'⟩,mem_filter.mpr
    ⟨mem_univ v,fun hp => hh (hp (near_vertex hn hj hy v))⟩⟩)



theorem Few.meets (H : Few S F₀ C h R x n j₀ j₁ o)
    (hn : Large n) (ht : TightLog n x) (hj : Between n j) (hl : side n ≤ L+3)
    (hr : j₀ ≤ k) (hs : j^98 = 2^k) (hb : j₁ < n) (hy : Flux.Near 1 o y₀)
    (hv : Cone c σ)
    (hd : ∀ z, Flux.Near (2*side n) o z → Tower S F₀ C h R k j₁ z →
      Seen p c σ (sample R (j^98) z)) :
    Weave.meets j p y₀ c R := by
  obtain ⟨E,hE,hc⟩ := H.towers hn ht hj hl hr hs hb hy
  refine ⟨E,hE,fun v h => ?_⟩
  have hh := hd _ (near_vertex hn hj hy v) (hc v h)
  have hi := (hj.place hn (s:=0) (by simp) hl).inside y₀
  change Close c (p.planar (Signal.coeff ((model j).loc y₀ v) (j^98)) R)
  rw [sample_plane _ _ _ (s:=j^98) hi.fits]
  exact hh.close hv (sample_mag _ _ hi.pos hi.fits)

theorem OpenAt.bright (H : OpenAt S F₀ C h R n j₀ j₁ o)
    (hn : Large n) (hj : Between n j) (hr : j₀ ≤ k) (hy : Flux.Near 1 o y₀)
    (hd : ∀ z, Flux.Near (2*side n) o z → Tower S F₀ C h R k j₁ z →
      Seen p c σ (sample R (j^98) z)) :
    Bright p c σ R j y₀ := fun v => by
  have hv := near_vertex hn hj hy v
  exact hd _ hv fun i hi hi' => H _ hv i (hr.trans hi) hi'


end Hubbard.Compass
