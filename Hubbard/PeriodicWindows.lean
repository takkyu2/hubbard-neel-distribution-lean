module

public import Hubbard.DyadicGap

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Readout Electron.Exchange Record Rotations LocalTurn
namespace Signal
variable {L : ℕ} {he : Even (L+3)} {p : ProbabilityMeasure Axis}
    {a : Mixed.V3} {g : Site L → ℝ}
    {m d b t u c : ℝ} {φ ψ : Ket (Site L)}
local notation "Y" => Site L
local notation "ω" => spinOrder (Site L)
open LocalTurn.Patch
variable {ι κ : Type} {T B j : ℕ} {F : Finset ι} {x : ι → Site L}
  {U : Finset κ} {z : κ → Site L} {τ : ℝ} {H : κ → Site L → ℝ}
variable {n e S : ℕ} {l : κ → Site L}
open Tile
variable {μ : Measure (Space (Site L))} [IsProbabilityMeasure μ]
  {i k : ℕ}
variable {N : ℕ} {hN : N+3 ≤ L+3} {r : Space (Site L)}
open Seed

def coord : Fin 3 → Mixed.V3 := ![(1,0,0),(0,1,0),(0,0,1)]

theorem coord_dir (i : Fin 3) : Direction (coord i) := by
  fin_cases i <;> norm_num [Direction,coord]

def spin (r : Space Y) (i : Fin 3) : Y → ℝ := obs (coord i) r

theorem spin_bound (r : Space Y) (i : Fin 3) (z : Y) : |spin r i z| ≤ 3/2 :=
  component_bound (coord_dir i) (r z)

theorem block_bound {f : Y → ℝ} (h : ∀ z, |f z| ≤ d) (x : Y)
    (hj : 0 < j) (hl : j ≤ L+3) : |block x j f| ≤ d := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [block,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(j:ℝ)^2)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_card_nsmul _ _ _ (fun z _ => h z))) (by positivity)).trans_eq ?_
  rw [nsmul_eq_mul,nodes_card _ hl]
  push_cast
  field_simp

theorem pair_coord (r : Space Y) (x y : Y) :
    pairRecord x y r = ∑ i, spin r i x * spin r i y := by
  simp [pairRecord,innerMark,spin,obs,component,coord,Fin.sum_univ_three]

def fromNat (p : Index) : Cell := (p.1,p.2)
def boxF (j : ℕ) := (grid j).image fromNat

theorem nat_inj : Function.Injective fromNat := by
  intro p q h
  exact Prod.ext (by exact_mod_cast (show (p.1:ℤ) = q.1 from congrArg Prod.fst h))
    (by exact_mod_cast (show (p.2:ℤ) = q.2 from congrArg Prod.snd h))

theorem box_card (j : ℕ) : (boxF j).card = j^2 := by
  rw [boxF,card_image_of_injective _ nat_inj,grid_size]

theorem localRead_coord (J : Finset Cell) (f : Cell → Y) (r : Space Y) :
    localRead J f r = ∑ i : Fin 3,
      ((1/(J.card:ℝ)) * ∑ k ∈ J, spin r i (f k))^2 := by
  simp only [localRead,pair_coord,mul_pow,inv_pow,one_div,← mul_sum]
  congr 1
  conv_rhs =>
    enter [2,i]
    rw [sq,sum_mul]
    simp only [mul_sum]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]

theorem read_flat (j : ℕ) (x : Y) (hl : j ≤ L+3)
    (f : Cell → Y) (hf : ∀ p ∈ grid j, f (fromNat p) = walk x p) (r : Space Y) :
    localRead (boxF j) f r = ∑ i : Fin 3, block x j (spin r i)^2 := by
  rw [localRead_coord,box_card,Nat.cast_pow,boxF]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_image nat_inj.injOn,block,points,sum_image (nodes_inj x hl)]
  exact congrArg (fun t : ℝ => (1/(j:ℝ)^2*t)^2)
    (sum_congr rfl fun p hp => congrArg (spin r i) (hf p hp))

theorem read_bound (J : Finset Cell) (hJ : J.Nonempty) (f : Cell → Y) (r : Space Y) :
    localRead J f r ≤ 9/4 := by
  have hj : 0 < (J.card:ℝ) := by exact_mod_cast card_pos.mpr hJ
  have hh (u : Cell) : ∑ k ∈ J, pairRecord (f u) (f k) r ≤ J.card*(9/4) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun _ _ => (le_abs_self _).trans (innerMark_bound _ _)
  unfold localRead
  apply (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ fun k _ => hh k) (by positivity)).trans_eq
  rw [nsmul_eq_mul]
  field_simp

def toSite (N : ℕ) (p : Index) : Site N := (p.1,p.2)

theorem indices_site {p : Index} (hp : p ∈ grid (N+3)) :
    indices N (toSite N p) = p := by
  rw [in_grid] at hp
  simp [indices,toSite,ZMod.val_natCast_of_lt hp.1,ZMod.val_natCast_of_lt hp.2]

theorem grid_sites (f : Site N → ℝ) :
    ∑ y, f y = ∑ p ∈ grid (N+3), f (toSite N p) := by
  have h : (grid (N+3)).image (toSite N) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_image.mpr ⟨indices N x,indices_mem _,by simp [indices,toSite]⟩
  rw [← h,sum_image]
  exact fun _ hp _ hq he => (indices_site hp).symm.trans
    ((congrArg (indices N) he).trans (indices_site hq))

theorem unfold_shift (x : Y) (hN : N+3 ≤ L+3) {p v : Index}
    (hp : p ∈ grid (N+3-j)) (hv : v ∈ grid j) :
    insertBox x hN (shiftMap N (toSite N p) (fromNat v)) = walk (walk x p) v := by
  have hx : p+v ∈ grid (N+3) := by
    rw [in_grid] at *
    simp only [Prod.fst_add,Prod.snd_add]
    omega
  have hh : shiftMap N (toSite N p) (fromNat v) = toSite N (p+v) := by
    simp [shiftMap,fromNat,toSite,project,Prod.mk_add_mk]
  rw [walk_walk,hh]
  change walk x (indices N (toSite N (p+v))) = _
  rw [indices_site hx]

def blockSq (x : Y) (j : ℕ) (r : Space Y) :=
  ∑ i : Fin 3, block x j (spin r i)^2

theorem flat_patch (x : Y) (hN : N+3 ≤ L+3) (hj : j ≤ N+3) {p : Index}
    (hp : p ∈ grid (N+3-j)) (r : Space Y) :
    localRead (boxF j) (insertBox x hN ∘ shiftMap N (toSite N p)) r =
      blockSq (walk x p) j r :=
  read_flat _ _ (hj.trans hN) _ (fun _ hv => unfold_shift x hN hp hv) r

theorem box_nonempty (hj : 0 < j) : (boxF j).Nonempty :=
  card_pos.mp (by rw [box_card]; positivity)

theorem grid_border (S j : ℕ) (hj : j ≤ S) :
    ((grid S \ grid (S-j)).card:ℝ) ≤ 2*(S:ℝ)*j := by
  have h : grid (S-j) ⊆ grid S := fun _ hp => grid_mono (Nat.sub_le ..) hp
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h),grid_size,grid_size,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hj]
  linarith only [sq_nonneg (j:ℝ)]

theorem squareRead_upper (x : Y) (hN : N+3 ≤ L+3) (hj : 0 < j) (hs : j ≤ N+3)
    (r : Space Y) :
    squareRead (boxF j) x hN r ≤
      (∑ p ∈ grid (N+3), blockSq (walk x p) j r) + (9/2)*((N:ℝ)+3)*j := by
  have ht : grid (N+3-j) ⊆ grid (N+3) := fun _ hp => grid_mono (Nat.sub_le ..) hp
  let f := fun p => localRead (boxF j) (insertBox x hN ∘ shiftMap N (toSite N p)) r
  have hh := sum_le_card_nsmul (grid (N+3) \ grid (N+3-j)) f (9/4)
    (fun p _ => read_bound _ (box_nonempty hj) _ _)
  rw [nsmul_eq_mul] at hh
  have hx := hh.trans (mul_le_mul_of_nonneg_right (grid_border _ _ hs) (by norm_num))
  have hy : ∑ p ∈ grid (N+3-j), f p ≤ ∑ p ∈ grid (N+3), blockSq (walk x p) j r :=
    (sum_congr rfl (fun _ hp => flat_patch x hN hs hp r)).trans_le
      (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  rw [squareRead,grid_sites,← sum_sdiff ht,add_comm]
  apply add_le_add hy
  apply hx.trans_eq
  push_cast
  ring

end Signal
end Hubbard
