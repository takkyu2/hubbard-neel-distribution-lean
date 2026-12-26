module

public import Hubbard.PhysicalBoard
public import Hubbard.EnergySeam

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY hiding term energy tip contact
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Exchange Transverse LocalTurn
namespace Seed
variable {L : ℕ} {r p m : ℝ} {he : Even (L+3)}
local notation "Y" => Site L
local notation "Γ" => squareBox he
local notation "ω" => spinOrder Y
variable {A B : Operator (Site L)} {ψ : Ket (Site L)} {S : Finset (Bond L)}
variable {I J : Finset (Site L)} {C : Finset (Bond L)}
  {d δ a : ℝ} {N : ℕ} {he' : Even (N+3)} {F : Finset Cell}
  {V : Operator (Site L)} {f : Site N ↪ Site L}
variable {x : Site L} {hN : N+3 ≤ L+3}
variable {i j : Site L}
variable {ι : Type} {G : Finset ι} {t u v : ℝ} {φ : Ket (Site L)}

def slope (N : ℕ) (δ : ℝ) :=
  2 * turnCost (capacity N δ) (XY.volume N*4) +
    error N (capacity N δ) δ (XY.volume N*4)

def admissible (N : ℕ) (a δ v r : ℝ) :=
  δ*(v*XY.volume N) ≤ δ*(a*XY.volume N) - 144*((N:ℝ)+3) - slope N δ*r

def garden (x : Y) (N : ℕ) := Halo.grow (Tile.points x (N+3)) 1

theorem capacity_nn (N : ℕ) (hd : 0 ≤ δ) : 0 ≤ capacity N δ :=
  mul_nonneg hd (mul_nonneg (XY.volume_pos N).le (by norm_num))

theorem one_square (he : Even (L+3)) (hP : Pays he' F a δ) (hF : F.Nonempty)
    (hd : 0 ≤ δ) (hr : 0 ≤ r) (hv : admissible N a δ v r)
    (x : Y) (hN : N+3 ≤ L+3) :
    Drops he r (capacity N δ) (garden x N) (inhibit F δ (insertBox x hN)) (δ*(v*XY.volume N)) := by
  obtain ⟨V,hV⟩ := decode (squareBox he) ω
  have hc : ((contact he univ (Tile.points x (N+3))).card:ℝ) ≤ XY.volume N*4 := by
    rw [XY.volume_eq]
    exact_mod_cast (contact_le he univ (Tile.points x (N+3))).trans_eq
      (by rw [Tile.nodes_card _ hN])
  have hm := capacity_nn N hd
  refine drops hm hr hV (insert_mem x hN) hP (square_match he' hV x hN)
    (witness he' hV hr hm hd hF _ hc) hc ?_
  unfold admissible slope at hv
  linarith only [hv]

def tally (F : Finset Cell) (G : Finset ι) (x : ι → Y) (hN : N+3 ≤ L+3) :=
  ∑ j ∈ G, board F physical (insertBox (x j) hN)

theorem square_energy (hP : Pays he' F a δ) (hF : F.Nonempty) (hd : 0 ≤ δ)
    (ht : 0 < t) (hu : 0 < u) (hv : admissible N a δ v (t/u))
    (hN : N+3 ≤ L+3) {x : ι → Y} (hs : (G : Set ι).PairwiseDisjoint fun j => garden (x j) N)
    (hg : Ground Γ ω t u ψ) (hn : mass φ = 1) (hf : Half ω φ) :
    t^2/u * δ * (v * (G.card * XY.volume N) - (ev φ (tally F G x hN)).re) ≤
      energy Γ ω t u φ - energy Γ ω t u ψ := by
  have hw := fun j (_hj : j ∈ G) => inhibit_data hd hF
    (f:=insertBox (x j) hN) (I:=garden (x j) N)
    (fun i => Halo.self _ _ (insert_mem (x j) hN i))
  have hh := variation_physical hu hg hn hf (capacity_nn N hd) hs hw
    (fun j _ => one_square he hP hF hd (div_pos ht hu).le hv (x j) hN)
  simp only [inhibit,ev_smul,Complex.re_ofReal_mul,← mul_sum] at hh
  rw [tally,ev_sum,Complex.re_sum]
  exact le_trans (le_of_eq (by ring)) hh

theorem threshold (ha : v < a) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 ≤ r → r ≤ r₀ → admissible N a δ v r := by
  have hh : 0 < δ*(a-v) := mul_pos hd (sub_pos.mpr ha)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (288/(δ*(a-v))))] with N hN
  have hp : 0 < (N:ℝ)+3 := by positivity
  rw [div_le_iff₀ hh] at hN
  have h := mul_le_mul_of_nonneg_right (show 288 ≤ ((N:ℝ)+3)*(δ*(a-v))
    by linarith only [hh,hN]) hp.le
  let d := |slope N δ|+1
  have h₀ : 0 < d := by unfold d; positivity
  refine ⟨1/d,by positivity,?_⟩
  intro r hr hh'
  have hs : slope N δ * r ≤ 1 := by
    rw [le_div_iff₀ h₀,mul_comm] at hh'
    exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (by unfold d; linarith)) hr).trans hh'
  rw [admissible,XY.volume_eq]
  linarith only [h,hs,Nat.cast_nonneg (α:=ℝ) N]

/-- A fixed-window seed inequality, uniform in the number and placement of squares. -/
theorem fixed_seed (hF : F.Nonempty) (hv : v < R^2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, Even (N+3) →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {L : ℕ} (he : Even (L+3)) (hN : N+3 ≤ L+3)
        {t u : ℝ}, 0 < t → 0 < u → t/u ≤ r₀ →
        ∀ {ι : Type} {G : Finset ι} {x : ι → Site L},
          (G : Set ι).PairwiseDisjoint (fun j => garden (x j) N) →
          ∀ {ψ φ : Ket (Site L)}, Ground (squareBox he) (spinOrder _) t u ψ →
            mass φ = 1 → Half (spinOrder _) φ →
            t^2/u * δ * (v * (G.card * XY.volume N) - (ev φ (tally F G x hN)).re) ≤
              energy (squareBox he) (spinOrder _) t u φ - energy (squareBox he) (spinOrder _) t u ψ := by
  obtain ⟨a,ha,hb⟩ := exists_between hv
  obtain ⟨δ,K,hd,hp⟩ := pays hF hb
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_ge_atTop K,threshold ha hd] with N hN hr
  intro he
  obtain ⟨r₀,hr₀,h⟩ := hr
  refine ⟨r₀,hr₀,?_⟩
  intro L he' hL t u ht hu hh ι G x hx ψ φ hg hn hf
  exact square_energy (hp N hN he) hF hd.le ht hu (h _ (div_pos ht hu).le hh) hL hx hg hn hf

end Seed
end Hubbard
