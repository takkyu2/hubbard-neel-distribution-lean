module

public import Hubbard.DistanceDetector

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
open XY hiding single energy term
variable {L s D n k j l K H : ℕ} {o y₀ z₀ i : Site L} {C A : ℝ} {R R' : Space (Site L)}
open Signal
variable {F : Site L → E} {t₀ : Signal.Index}

variable {B J₀ : Finset (Site L)} {ρ ζ α β ξ : ℝ}

variable {F₀ : Finset Plane} {D₀ : ℕ}



theorem edited_sample (o : Site L) (hL : s ≤ L+3)
    (he : ∀ z, z ≠ i → R z = R' z) :
    ‖sample R s o - sample R' s o‖ ≤ 3/(s:ℝ)^2 := by
  rw [sample,sample,← mean_sub,mean,nodes_card _ hL,Nat.cast_pow,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ ((s:ℝ)^2)⁻¹),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hi : i ∈ points o s
  · rw [sum_eq_single_of_mem i hi (fun x _ hx => by rw [he x hx,sub_self])]
    exact (norm_sub_le ..).trans ((add_le_add (measured_bound _) (measured_bound _)).trans_eq
      (by norm_num))
  rw [sum_eq_zero (fun z hz => by
    rw [he z (fun h => hi (h ▸ hz)),sub_self]),norm_zero]
  norm_num

theorem pixel_cont (p : Plane) (C : ℝ) (j : ℕ) (o : Site L) :
    Continuous fun R => pixel p C R j o := by
  exact ((Mesh.angle_cont _ _ _ _).smul continuous_const).sub
    ((Mesh.angle_cont _ _ _ _).smul continuous_const)

theorem coarse_cont (p : Plane) (C : ℝ) (j s : ℕ) (o : Site L) :
    Continuous fun R => coarse p C R j s o := by
  unfold coarse mean
  exact (continuous_const (y:=((points o s).card:ℝ)⁻¹)).smul
    (continuous_finsetSum (points o s) fun i _ => pixel_cont p C j i)



theorem edited_coarse (p : Plane) (hC : 0 ≤ C) (o : Site L) (hL : s ≤ L+3)
    (hn : Large n) (hj : Between n j) (he : ∀ z, z ≠ i → R z = R' z) :
    ‖coarse p C R j s o - coarse p C R' j s o‖ ≤ 4*C*(side n:ℝ)^2/(s:ℝ)^2 := by
  have hl := Flux.chart_sum p hC (points o s) hj hn he
  have hr := Flux.chart_sum (turn p) hC (points o s) hj hn he
  rw [coarse,coarse,← mean_sub,mean,nodes_card _ hL,Nat.cast_pow,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ ((s:ℝ)^2)⁻¹),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le ..).trans
  refine le_trans ?_ ((add_le_add hl hr).trans_eq (by ring))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [pixel,pixel,assemble_sub]
  exact assemble_bound ..



theorem sample_sensor (hy : Flux.Near (8*s) o y₀) (hL : s ≤ L+3) :
    Sensor (Flux.hood o (10*s)) (3/(s:ℝ)^2) (fun R => sample R s y₀) :=
  ⟨sample_cont y₀ s,fun _ _ h => mean_congr fun _ hz => congrArg measured
    (h _ (Flux.points_nest hy (by omega : 8*s+s ≤ 10*s) hz)),
    fun _ _ _ he => by rw [dist_eq_norm];exact edited_sample _ hL he⟩

theorem coarse_sensor (p : Plane) (hC : 0 ≤ C) (hy : Flux.Near (8*s) o y₀) (hL : s ≤ L+3)
    (hn : Large n) (hj : Between n j) (hs : side n ≤ s) :
    Sensor (Flux.hood o (10*s)) (4*C*(side n:ℝ)^2/(s:ℝ)^2)
      (fun R => coarse p C R j s y₀) := by
  refine ⟨coarse_cont p C j s y₀,?_,fun _ _ _ he => ?_⟩
  · intro u v he
    apply mean_congr
    intro z hz
    have hw : (model j).width ≤ s :=
      (hj.width hn).trans (le_trans (by
        rw [side,show n^170 = n*n^169 from pow_succ' n 169]
        exact Nat.mul_le_mul_right _ (le_trans (by norm_num) hn.hundred)) hs)
    have ht := Flux.points_nest (hy.add (Flux.near_points hz))
      (by omega : 8*s+s+(model j).width ≤ 10*s)
    have hc (p : Plane) : Flux.chart p C u j z = Flux.chart p C v j z :=
      (model j).angle_dep p z C fun i hi => he i (ht hi)
    rw [pixel,pixel,hc,hc]
  rw [dist_eq_norm]
  exact edited_coarse _ hC _ hL hn hj he



def meshAt (n : ℕ) (b : Bool) : ℕ := if b then 2*n else n

theorem meshAt_between (n : ℕ) (b : Bool) : Between n (meshAt n b) := by
  unfold meshAt Between
  split <;> omega

def fields (F₀ : Finset Plane) (C : ℝ) (n s : ℕ) (o : Site L) (R : Space (Site L)) :=
  ((fun i : ↥(Flux.hood o (8*s)) => sample R s i.val),
   fun p : ↥F₀ => fun b : Bool => fun i : ↥(Flux.hood o (8*s)) =>
     coarse p.val C R (meshAt n b) s i.val)

def modulus (C : ℝ) (n s : ℕ) := (3+4*C*(side n:ℝ)^2)/(s:ℝ)^2

theorem fields_sensor (F₀ : Finset Plane) (hC : 0 ≤ C) (o : Site L)
    (hn : Large n) (hs : side n ≤ s) (hL : s ≤ L+3) :
    Sensor (Flux.hood o (10*s)) (modulus C n s) (fields F₀ C n s o) := by
  have hb : 0 ≤ modulus C n s := by unfold modulus; positivity
  refine Sensor.product (sensor_pi hb fun i => ?_) (sensor_pi hb fun p =>
    sensor_pi hb fun b => sensor_pi hb fun i => ?_)
  · exact (sample_sensor (Flux.in_hood.mp i.property) hL).weaken (Set.Subset.refl _)
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  exact (coarse_sensor p.val hC (Flux.in_hood.mp i.property) hL hn (meshAt_between n b) hs).weaken
    (Set.Subset.refl _) (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by norm_num))
      (by positivity))



structure Perturb (F₀ : Finset Plane) (C : ℝ) (n s : ℕ) (o : Site L)
    (R R' : Space (Site L)) (δ : ℝ) : Prop where
  raw : ∀ y, Flux.Near (8*s) o y → ‖sample R s y - sample R' s y‖ ≤ δ
  phase : ∀ p ∈ F₀, ∀ b y, Flux.Near (8*s) o y →
    ‖coarse p C R (meshAt n b) s y - coarse p C R' (meshAt n b) s y‖ ≤ δ

theorem perturb (hd : 0 ≤ δ)
    (h : dist (fields F₀ C n s o R) (fields F₀ C n s o R') ≤ δ) :
    Perturb F₀ C n s o R R' δ := by
  rw [Prod.dist_eq,max_le_iff] at h
  constructor
  · intro y hy
    rw [← dist_eq_norm]
    exact (dist_pi_le_iff hd).mp h.1 ⟨y,Flux.in_hood.mpr hy⟩
  intro p hp b y hy
  rw [← dist_eq_norm]
  exact (dist_pi_le_iff hd).mp ((dist_pi_le_iff hd).mp
    ((dist_pi_le_iff hd).mp h.2 ⟨p,hp⟩) b) ⟨y,Flux.in_hood.mpr hy⟩


end Hubbard.Compass
