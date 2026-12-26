module

public import Hubbard.FiniteProbes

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

variable {A₀ Q : Finset (Site L)} {r₁ r₂ : ℕ}

variable {O : Finset (Flux.Probe (arena o s) n s)}



/-- Subdivide an integer displacement into at most n short ones. -/
theorem steps_le {f : ℕ → ℝ} (hk : k ≤ n*s)
    (hf : ∀ i d, i+d ≤ k → d ≤ s → |f (i+d)-f i| ≤ b) :
    |f k-f 0| ≤ n*b := by
  induction n generalizing k with
  | zero => rw [zero_mul] at hk; simp [Nat.eq_zero_of_le_zero hk]
  | succ n ih =>
    rw [Nat.succ_mul] at hk
    have ht := ih (k:=k-s) (by omega) fun i d hi hd => hf i d (by omega) hd
    have hw := hf (k-s) (k-(k-s)) (by omega) (by omega)
    rw [Nat.add_sub_of_le (Nat.sub_le _ _)] at hw
    exact ((abs_sub_le _ _ _).trans (add_le_add hw ht)).trans_eq (by push_cast;ring)

theorem spatial_le (f : Site L → ℝ)
    (hf : ∀ z, Flux.Near (8*s) o z → ∀ a d, d ≤ s → |f (walk z (d • ray a)) - f z| ≤ b)
    (hy : Flux.Near (8*s) o y₀) :
    |f y₀-f (retreat o (8*s))| ≤ 32*b := by
  let u := retreat o (8*s)
  obtain ⟨⟨i,j⟩,hi,rfl⟩ := in_square.mp hy.cover
  obtain ⟨hx,hy⟩ := in_grid.mp hi
  dsimp at hx hy
  have he {a b} (ha : a ≤ i) (hb : b ≤ j) : Flux.Near (8*s) o (walk u (a,b)) :=
    in_hood.mp (in_square.mpr ⟨(a,b),in_grid.mpr ⟨ha.trans_lt hx,hb.trans_lt hy⟩,rfl⟩)
  have hx' : |f (walk u (i,0))-f (walk u (0,0))| ≤ (16:ℕ)*b := by
    refine steps_le (s:=s) (f:=fun k => f (walk u (k,0))) (by omega) ?_
    intro k d hk hd
    have h := hf _ (he (a:=k) (b:=0) (by omega) (by omega)) true d hd
    simpa only [ray_mul,ite_true,walk_walk,Prod.mk_add_mk,add_zero] using h
  have hy' : |f (walk u (i,j))-f (walk u (i,0))| ≤ (16:ℕ)*b := by
    refine steps_le (s:=s) (f:=fun k => f (walk u (i,k))) (by omega) ?_
    intro k d hk hd
    have h := hf _ (he (a:=i) (b:=k) le_rfl (by omega)) false d hd
    simpa only [ray_mul,Bool.false_eq_true,ite_false,walk_walk,Prod.mk_add_mk,add_zero] using h
  rw [show walk u (0,0) = u from congrFun shift_zero _] at hx'
  exact ((abs_sub_le _ _ _).trans (add_le_add hy' hx')).trans_eq (by norm_num;ring)



theorem Menu.compare (H : Menu o n s O) (hs : 0 < s)
    (h : ∀ P ∈ O, P.value (chart p C R) ≤ (s:ℝ)*b)
    (P : Flux.Probe (arena o s) n s) (hP : P ∈ O) {t : ℝ}
    (he : P.value (chart p C R) = (s:ℝ)*t) :
    |t| ≤ b := by
  have hf := h _ (H.flip _ hP)
  rw [Flux.Probe.reverse_value,he] at hf
  have hg := h P hP
  rw [he] at hg
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < s by exact_mod_cast hs)
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  have hx : |(s:ℝ)*t| = s*|t| := by rw [abs_mul,abs_of_pos hp]
  rw [← hx]
  exact abs_le.mpr ⟨by linarith only [hf],hg⟩

theorem Menu.local_le (H : Menu o n s O) (hs : 0 < s)
    (h : ∀ P ∈ O, P.value (chart p C R) ≤ (s:ℝ)*b)
    (hy : Flux.Near (8*s) o y₀) :
    |slice p C R (2*n) s y₀-slice p C R (2*n) s (retreat o (8*s))| ≤ 32*b := by
  refine spatial_le _ ?_ hy
  intro z hz a d hd
  obtain ⟨P,hP,he⟩ := H.move z hz a d hd
  exact H.compare hs h P hP (he _)



theorem Menu.detect {O : Finset (Flux.Probe (arena o s) T.mesh s)}
    (H : Menu o T.mesh s O) (hs : 0 < s)
    (hc : 0 ≤ T.osc) (hd : Discrepancy T p C R s o) :
    ∃ P ∈ O, (s:ℝ)*(T.osc/128) < P.value (chart p C R) := by
  by_contra! h
  rcases hd with ⟨y,hy,z,hz,he⟩|⟨y,hy,he⟩
  · have h₁ := H.local_le hs h hy
    have h₂ := H.local_le hs h hz
    rw [abs_sub_comm] at h₂
    have ha := (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
    linarith only [ha,he]
  obtain ⟨P,hP,hg⟩ := H.level _ hy
  have h₀ : |slice p C R (2*T.mesh) s y - slice p C R T.mesh s y| ≤ T.osc/128 :=
    H.compare hs h P hP (hg _)
  linarith only [he,h₀,hc]



/-- Extract a pre-enumerated probe of positive sign from a strict failure. -/
theorem Ready.probe {O : Finset (Flux.Probe (arena o s) T.mesh s)}
    (H : Ready T U R p C s l o a h σ ρ η)
    (c : Promotion L T U s l C m h σ δ ρ η) (hp : p ∈ F₀)
    (hc : 0 ≤ T.osc) (hm : Menu o T.mesh s O)
    (hg : ¬Good T F₀ C (h/16) R s o) :
    ∃ q ∈ F₀, ‖p.a-q.a‖ ≤ h/4 ∧ ∃ v, (v = q ∨ v = turn q) ∧
      ∃ P ∈ O, (s:ℝ)*(T.osc/128) < P.value (chart v C R) := by
  obtain ⟨q,hq,hd,v,hv,hs⟩ := H.alternative c hp hg
  exact ⟨q,hq,hd,v,hv,hm.detect (c.pos.trans_le c.order) hc hs⟩


end Hubbard.Compass
