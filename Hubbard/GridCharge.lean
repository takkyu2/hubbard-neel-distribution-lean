module

public import Hubbard.SpinGaussian

@[expose] public section
noncomputable section
open Classical Filter Topology XY Finset
namespace Hubbard
namespace LocalTurn
namespace Tile
variable {n i k : ℕ}

def line (n : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range n, (f j - f (j+1))^2

theorem line_bound (f : ℕ → ℝ) (hik : i ≤ k) (hk : k ≤ n) :
    (f k - f i)^2 ≤ n * line n f := by
  have hh := sum_mul_sq_le_sq_mul_sq (Ico i k) (fun _ => (1:ℝ))
    (fun j => f (j+1) - f j)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,
    sum_Ico_sub f hik] at hh
  apply hh.trans
  have hc : ((k-i:ℕ):ℝ) ≤ n := by exact_mod_cast (show k-i ≤ n by omega)
  refine mul_le_mul hc ?_ (by positivity) (by positivity)
  have hs : Ico i k ⊆ range n := fun j h => mem_range.mpr ((mem_Ico.mp h).2.trans_le hk)
  calc
    _ = ∑ j ∈ Ico i k, (f j - f (j+1))^2 := sum_congr rfl (fun j _ => by ring)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)

theorem line_any (f : ℕ → ℝ) (hi : i < n) (hk : k < n) :
    (f i - f k)^2 ≤ n * line n f := by
  rcases le_total k i with h|h
  · exact line_bound f h hi.le
  rw [show (f i - f k)^2 = (f k - f i)^2 by ring]
  exact line_bound f h hk.le

theorem light_line (hn : 0 < n) (g : ℕ → ℝ) :
    ∃ k ∈ range n, (n:ℝ)*g k ≤ ∑ i ∈ range n, g i := by
  apply exists_le_of_sum_le (nonempty_range_iff.mpr hn.ne')
  rw [← mul_sum,sum_const,card_range,nsmul_eq_mul]

theorem product_le {a b c R S N : ℝ} (hN : 0 < N)
    (h₁ : (a-b)^2 ≤ N*R) (h₂ : (b-c)^2 ≤ N*S) (u : ℝ) :
    2*N*(u*a - u*c - N^2*u^2) ≤ R + S := by
  apply le_of_mul_le_mul_left _ hN
  linarith only [sq_nonneg (N^2*u - (a-b)),sq_nonneg (N^2*u - (b-c)),h₁,h₂]

def grad (n : ℕ) (z : ℕ → ℕ → ℝ) := ∑ i ∈ range n, ∑ j ∈ range n,
  ((z i j - z (i+1) j)^2 + (z i j - z i (j+1))^2)

theorem grid (h z : ℕ → ℕ → ℝ) (hn : 0 < n)
    (hh : ∑ i ∈ range n, ∑ j ∈ range n, h i j = 0) :
    (∑ i ∈ range n, ∑ j ∈ range n, h i j * z i j) ≤
      (n:ℝ)^2 * (∑ i ∈ range n, ∑ j ∈ range n, (h i j)^2) + grad n z / 2 := by
  obtain ⟨k,hk,hcol⟩ := light_line hn (fun i => line n (z i))
  let R (j : ℕ) := line n (fun i => z i j)
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : ∑ i ∈ range n, ∑ j ∈ range n,
      2*(n:ℝ)*(h i j*z i j - h i j*z k 0 - (n:ℝ)^2*(h i j)^2) ≤
      ∑ _i ∈ range n, ∑ j ∈ range n, (R j + line n (z k)) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    exact product_le hN (line_any (fun m => z m j) (mem_range.mp hi) (mem_range.mp hk))
      (line_any (z k) (mem_range.mp hj) hn) (h i j)
  simp only [← mul_sum,sum_sub_distrib,← sum_mul,hh,zero_mul,sub_zero,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul] at ht
  have hx : grad n z = (∑ j ∈ range n, R j) + ∑ i ∈ range n, line n (z i) := by
    simp only [grad,R,line,sum_add_distrib]
    rw [sum_comm (f:=fun i j => (z i j - z (i+1) j)^2)]
  rw [hx]
  apply le_of_mul_le_mul_left _ hN
  linarith only [ht,mul_le_mul_of_nonneg_left hcol hN.le]

variable {L : ℕ} (he : Even (L+3))
local notation "Y" => Site L

def node (x : Y) (i j : ℕ) : Y := x + ((i:Coord L),(j:Coord L))

def points (x : Y) (n : ℕ) :=
  (range n ×ˢ range n).image (fun p => node x p.1 p.2)

theorem nodes_inj (x : Y) (hn : n ≤ L+3) :
    Set.InjOn (fun p => node x p.1 p.2) ((range n ×ˢ range n : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨i,j⟩ hi ⟨k,l⟩ hk he
  simp only [mem_coe,mem_product,mem_range] at hi hk
  have hh : ((i:Coord L),(j:Coord L)) = ((k:Coord L),(l:Coord L)) := add_left_cancel he
  have h₁ := congrArg (fun p => p.1.val) hh
  have h₂ := congrArg (fun p => p.2.val) hh
  simp only [ZMod.val_natCast_of_lt (hi.1.trans_le hn),ZMod.val_natCast_of_lt (hi.2.trans_le hn),
    ZMod.val_natCast_of_lt (hk.1.trans_le hn),ZMod.val_natCast_of_lt (hk.2.trans_le hn)] at h₁ h₂
  exact Prod.ext h₁ h₂

theorem nodes_sum (x : Y) (hn : n ≤ L+3) (F : Y → ℝ) :
    ∑ i ∈ points x n, F i = ∑ i ∈ range n, ∑ j ∈ range n, F (node x i j) := by
  rw [points,sum_image (nodes_inj x hn),sum_product]

theorem nodes_card (x : Y) (hn : n ≤ L+3) : (points x n).card = n^2 := by
  rw [points,card_image_of_injOn (nodes_inj x hn),card_product,card_range,pow_two]

def strain (z : Y → ℝ) (i : Y) :=
  ∑ b, (z i - z ((Electron.squareBox he).next i b))^2

theorem strain_nn (z : Y → ℝ) (i : Y) : 0 ≤ strain he z i :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem strain_grid (x : Y) (hn : n ≤ L+3) (z : Y → ℝ) :
    (∑ i ∈ points x n, strain he z i) = grad n (fun i j => z (node x i j)) := by
  rw [nodes_sum x hn,grad]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hx : (Electron.squareBox he).next (node x i j) false = node x (i+1) j := by
    simp [node,Electron.squareBox,step,project,add_assoc]
  have hy : (Electron.squareBox he).next (node x i j) true = node x i (j+1) := by
    simp [node,Electron.squareBox,step,project,add_assoc]
  rw [strain,Fintype.sum_bool,hx,hy,add_comm]

theorem local_charge (x : Y) (hn : 0 < n) (hs : n ≤ L+3) {h : Y → ℝ}
    (hh : ∑ i ∈ points x n, h i = 0) (z : Y → ℝ) :
    (∑ i ∈ points x n, h i * z i) ≤
      (n:ℝ)^2 * (∑ i ∈ points x n, h i ^ 2) + (∑ i ∈ points x n, strain he z i)/2 := by
  rw [nodes_sum x hs] at hh
  rw [strain_grid he x hs,nodes_sum x hs,nodes_sum x hs]
  exact grid (fun i j => h (node x i j)) (fun i j => z (node x i j)) hn hh

theorem total_strain (z : Y → ℝ) :
    Transverse.dirichlet (Electron.squareBox he) z = ∑ i, strain he z i := by
  rw [Transverse.dirichlet,Fintype.sum_prod_type]
  rfl

def Charged (A : Finset Y) (h : Y → ℝ) (c : ℝ) :=
  (∀ i, i ∉ A → h i = 0) ∧
    ∀ z : Y → ℝ, (∑ i, h i*z i) ≤ c + 2 * ∑ i ∈ A, strain he z i

variable {ι : Type} {F : Finset ι} {x : ι → Site L} {s : ι → ℕ}
    {h : Site L → ℝ} {A : Finset (Site L)} {c : ℝ}

theorem packed (hn : ∀ a ∈ F, 0 < s a) (hs : ∀ a ∈ F, s a ≤ L+3)
    (hd : (F : Set ι).PairwiseDisjoint (fun a => points (x a) (s a)))
    (ha : F.biUnion (fun a => points (x a) (s a)) ⊆ A)
    (hz : ∀ i, i ∉ F.biUnion (fun a => points (x a) (s a)) → h i = 0)
    (hh : ∀ a ∈ F, ∑ i ∈ points (x a) (s a), h i = 0) :
    Charged he A h (∑ a ∈ F, (s a:ℝ)^2 * ∑ i ∈ points (x a) (s a), h i ^ 2) := by
  refine ⟨fun i hi => hz i (fun h' => hi (ha h')),?_⟩
  intro z
  let U := F.biUnion (fun a => points (x a) (s a))
  have hu : (∑ i ∈ U, h i*z i) = ∑ i, h i*z i :=
    sum_subset (subset_univ _) (fun i _ hi => by rw [hz i hi,zero_mul])
  have ht := sum_le_sum (s:=F) (fun a h' =>
    local_charge he (x a) (hn a h') (hs a h') (hh a h') z)
  rw [sum_add_distrib,← sum_div,← sum_biUnion hd,← sum_biUnion hd,hu] at ht
  have hc : (∑ i ∈ U, strain he z i) ≤ ∑ i ∈ A, strain he z i :=
    sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => strain_nn he z i)
  have hb : 0 ≤ ∑ i ∈ A, strain he z i := sum_nonneg fun i _ => strain_nn he z i
  linarith only [ht,hc,hb]

variable {he}

theorem Charged.budget (hc : Charged he A h c) : Budget he h c := by
  intro z
  rw [total_strain]
  exact (hc.2 z).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => strain_nn he z i))
    (by norm_num)))

theorem Charged.pressure_le (hc : Charged he A h c) :
    refExcess he (staggerField h) 0 ≤ c := ref_gaussian he hc.budget

end Tile
end LocalTurn
end Hubbard
