module

public import Hubbard.DoublingWindow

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



/-- A direction and the coordinate used to transport it. -/
structure Mark where
  face : Vector
  value : Vector

variable {X Y Z : Mark}

def Here (p : Plane) (h : ℝ) (a : Vector) (d : ℝ) (X : Mark) :=
  ‖X.face-p.a‖ ≤ h/2 ∧ ‖X.value-a‖ ≤ d

/-- Budget d for one route, in either direction. The bound on the
coordinate at the initial site is arbitrary, subject to the total budget. -/
def Via (p : Plane) (h : ℝ) (X Y : Mark) (d : ℝ) :=
  ∀ a, ‖a‖ ≤ h/16 → ∀ b, b+d ≤ h/16 → Here p h a b X → Here p h a (b+d) Y

structure Link (p : Plane) (h : ℝ) (X Y : Mark) (d : ℝ) : Prop where
  nn : 0 ≤ d
  forth : Via p h X Y d
  back : Via p h Y X d

theorem Here.more (ha : Here p h a d X) (he : d ≤ b) : Here p h a b X :=
  ⟨ha.1,ha.2.trans he⟩

theorem Link.refl (p : Plane) (h : ℝ) (X : Mark) : Link p h X X 0 :=
  ⟨le_rfl,fun _ _ _ _ hx => by simpa using hx,fun _ _ _ _ hx => by simpa using hx⟩

theorem Link.symm (hx : Link p h X Y d) : Link p h Y X d :=
  ⟨hx.nn,hx.back,hx.forth⟩

theorem Link.mono (hx : Link p h X Y d) (hd : d ≤ b) : Link p h X Y b := by
  refine ⟨hx.nn.trans hd,?_,?_⟩
  · exact fun a ha t ht hg => (hx.forth _ ha _ ((by gcongr : t+d ≤ t+b).trans ht) hg).more
      (by gcongr)
  exact fun a ha t ht hg => (hx.back _ ha _ ((by gcongr : t+d ≤ t+b).trans ht) hg).more
    (by gcongr)

theorem Link.trans (hx : Link p h X Y d) (hy : Link p h Y Z b) :
    Link p h X Z (d+b) := by
  refine ⟨add_nonneg hx.nn hy.nn,?_,?_⟩
  · intro a ha t ht hg
    rw [← add_assoc] at ht ⊢
    exact hy.forth _ ha _ ht (hx.forth _ ha _ ((le_add_of_nonneg_right hy.nn).trans ht) hg)
  intro a ha t ht hg
  rw [add_comm d b,← add_assoc] at ht ⊢
  exact hx.back _ ha _ ht (hy.back _ ha _ ((le_add_of_nonneg_right hx.nn).trans ht) hg)



theorem lift_pole (p : Plane) : lift p p.a = 0 := by
  have ht : dot p.t p.a = 0 := by rw [dot_symm];exact dot_cross ..
  have he : dot (turn p).t p.a = 0 := by rw [dot_symm];exact dot_cross ..
  simp only [lift,assemble,atPlane,ht,he,zero_mul,zero_div,zero_smul,sub_zero]

theorem pole_bound (hh : h ≤ 1/510) (hu : Direction u) (ha : ‖u-p.a‖ ≤ h) :
    ‖u-p.a‖ ≤ 2*‖lift p u‖ ∧ ‖lift p u‖ ≤ 2*‖u-p.a‖ := by
  have ht : ‖p.a-p.a‖ ≤ h := by rw [sub_self,norm_zero];exact (norm_nonneg _).trans ha
  simpa only [lift_pole,sub_zero] using
    And.intro (lift_inverse hh hu p.ha ha ht) (lift_lip hh hu p.ha ha ht)

def Stable (p : Plane) (h : ℝ) (X : Mark) :=
  Direction X.face ∧ (‖X.face-p.a‖ ≤ h → ‖lift p X.face-X.value‖ ≤ h/16)

theorem return_cap (hh : h ≤ 1/510) (hy : Stable p h Y) (hn : ‖Y.face-p.a‖ ≤ h)
    (ha : ‖a‖ ≤ h/16) (hd : d ≤ h/16) (he : ‖Y.value-a‖ ≤ d) : Here p h a d Y := by
  refine ⟨?_,he⟩
  have h₁ := (norm_le_norm_sub_add Y.value a).trans (add_le_add he ha)
  have h₂ := (norm_le_norm_sub_add _ _).trans (add_le_add (hy.2 hn) h₁)
  linarith only [(pole_bound hh hy.1 hn).1,h₂,hd,norm_nonneg a,ha]



theorem local_link (hh : h ≤ 1/510) (hx : Stable p h X) (hy : Stable p h Y)
    (hm : ‖X.face-Y.face‖ ≤ h/2) (hd : 0 ≤ d)
    (hl : ‖X.face-p.a‖ ≤ h → ‖Y.face-p.a‖ ≤ h → ‖X.value-Y.value‖ ≤ d) :
    Link p h X Y d := by
  have h₀ := (norm_nonneg _).trans hm
  refine ⟨hd,?_,?_⟩
  · intro a ha t ht hg
    have hn : ‖Y.face-p.a‖ ≤ h :=
      (two_norm ((norm_sub_rev ..).le.trans hm) hg.1).trans_eq (by ring)
    apply return_cap hh hy hn ha ht
    exact (two_norm ((norm_sub_rev ..).le.trans (hl (hg.1.trans (by linarith)) hn)) hg.2).trans_eq
      (by ring)
  intro a ha t ht hg
  have hn : ‖X.face-p.a‖ ≤ h := (two_norm hm hg.1).trans_eq (by ring)
  exact return_cap hh hx hn ha ht ((two_norm (hl hn (hg.1.trans (by linarith))) hg.2).trans_eq
    (by ring))


end Hubbard.Compass
