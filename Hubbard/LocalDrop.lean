module

public import Hubbard.PatchBackground
public import Hubbard.PatchAxis

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY hiding term energy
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
variable {b K : ℝ}

def Witness (he : Even (L+3)) (C : Finset (Bond L)) (r m δ K : ℝ) (W O : Operator Y) :=
  ∀ φ : Ket Y, mass φ = 1 → Sparse φ (allowed m C.card * r) →
    (ev (forward he C r *ᵥ φ) W).re ≤ -δ * (ev φ O).re + K*r

theorem compare_top (hw : WithinSites J A) (hd : Disjoint J (Halo.grow I 1))
    (hA : Nearby he A m) (hm : 0 ≤ m) (hr : 0 ≤ r) (hB : Nearby he (A+B) m)
    (hv : Decode Γ ω V) (hP : Pays he' F a δ)
    (hM : Match he (contact he S I) (play (innerMap f) V (top he')) b)
    (hW : Witness he (contact he S I) r m δ K B (play (innerMap f) V (observed N F))) :
    let C := contact he S I
    pressure (change he S r (A+B)) ≤
      pressure (change he (S \ C) r A) + r^2 * (best (top he') + b - δ*(a*XY.volume N)) +
        (turnCost m C.card + K) * r^3 := by
  let C := contact he S I
  obtain ⟨φ,hφ,hx⟩ := (peak_pressure (change_adj he S r hB.1)).attained
  obtain ⟨χ,hχ,hc⟩ := backward_state he C r hφ
  rw [← hc] at hx
  have hs : Sparse χ (allowed m C.card * r) :=
    backward_sparse he C hχ hr (hB.sparse hm hr (S:=S) ⟨(act_norm (forward_gate he C r) _).trans hχ,hx⟩)
  have hu := (abs_le.mp (modified_turn hw hd hχ hm hr (S:=S) (he:=he) hs)).2
  have hh := (peak_pressure (change_adj he (S \ C) r hA.1)).test hχ
  have ht := (abs_le.mp (hM χ hχ)).2
  have hp := hP.transplant hv.unit f hχ
  have hb := hW χ hχ hs
  conv_lhs at hx =>
    rw [show change he S r (A+B) = change he S r A + ((r^2:ℝ):ℂ) • B by
      rw [change,change,smul_add,add_assoc],ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul]
  dsimp only
  linarith only [hh,hu,hx,mul_le_mul_of_nonneg_left ht (sq_nonneg r),
    mul_le_mul_of_nonneg_left hp (sq_nonneg r),mul_le_mul_of_nonneg_left hb (sq_nonneg r)]

def Drops (he : Even (L+3)) (r m : ℝ) (I : Finset Y) (B : Operator Y) (z : ℝ) :=
  ∀ (J : Finset Y) (A : Operator Y), WithinSites J A → Disjoint J I →
    Nearby he A m → Nearby he (A+B) m →
    pressure (change he univ r (A+B)) ≤ pressure (change he univ r A) - r^2*z

theorem turn_mono {c n : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c) (hn : c ≤ n) :
    turnCost m c ≤ turnCost m n := by
  have hp : 0 ≤ n := hc.trans hn
  unfold turnCost LocalTurn.cost allowed
  gcongr

theorem drops (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hv : Decode Γ ω V) (hf : ∀ i, f i ∈ I) (hP : Pays he' F a δ)
    (hM : Match he (contact he univ I) (play (innerMap f) V (top he')) b)
    (hW : Witness he (contact he univ I) r m δ K B (play (innerMap f) V (observed N F)))
    {n z : ℝ} (hn : ((contact he univ I).card:ℝ) ≤ n)
    (hz : z ≤ δ*(a*XY.volume N) - 2*b - (2*turnCost m n + K)*r) :
    Drops he r m (Halo.grow I 1) B z := by
  intro J A hw hd hA hB
  have hl := compare_bottom hw hd hA hm hr hv hf hM
  have hu := compare_top hw hd hA hm hr hB hv hP hM hW
  have ht := turn_mono hm (by positivity) hn
  dsimp only at hl hu
  linarith only [hl,hu,mul_le_mul_of_nonneg_right ht (pow_nonneg hr 3),
    mul_le_mul_of_nonneg_left hz (sq_nonneg r)]

variable {ι : Type} {G : Finset ι} {D : ι → Finset (Site L)}
  {W : ι → Operator (Site L)} {z : ℝ}

theorem many_drops (hm : 0 ≤ m) (hd : (G : Set ι).PairwiseDisjoint D)
    (hW : ∀ j ∈ G, (W j).IsHermitian ∧ ‖W j‖ ≤ m ∧ WithinSites (D j) (W j))
    (hz : ∀ j ∈ G, Drops he r m (D j) (W j) z) :
    pressure (change he univ r (∑ j ∈ G, W j)) ≤
      pressure (change he univ r 0) - r^2*(G.card*z) := by
  induction G using Finset.induction_on with
  | empty => simp
  | @insert j G hj ih =>
    have hi := mem_insert_self j G
    have hd' : (G : Set ι).PairwiseDisjoint D :=
      fun _ hx _ hy => hd (mem_insert_of_mem hx) (mem_insert_of_mem hy)
    have hw := fun k (hk : k ∈ G) => hW k (mem_insert_of_mem hk)
    have hh := ih hd' hw (fun k hk => hz k (mem_insert_of_mem hk))
    have hs : WithinSites (G.biUnion D) (∑ k ∈ G, W k) :=
      within_sum (fun k hk => WithinSites.mono (hw k hk).2.2 (subset_biUnion_of_mem _ hk))
    have ht : Disjoint (G.biUnion D) (D j) :=
      (disjoint_biUnion_left _ _ _).mpr fun k hk =>
        hd (mem_insert_of_mem hk) hi (ne_of_mem_of_not_mem hk hj)
    have hn := all_nearby (he:=he) hm hd hW
    rw [sum_insert hj,add_comm (W j)] at hn ⊢
    have hu := hz j hi _ _ hs ht (all_nearby hm hd' hw) hn
    rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    linarith only [hu,hh]

theorem variation_cost {φ : Ket Y} (hg : Ground Γ ω r 1 ψ) (hn : mass φ = 1)
    (hA : A.IsHermitian)
    (hw : pressure (change he univ r A) ≤ pressure (change he univ r 0) - r^2*z) :
    r^2*(z + (ev φ A).re) ≤ Patch.cost he r ψ φ := by
  have hu := (peak_pressure (change_adj he univ r hA)).test hn
  have hh := hu.trans hw
  have hb : onBonds (L:=L) univ r = fun _ _ => r := by funext e d; simp [onBonds]
  rw [change,change,smul_zero,add_zero,box_uniform,Patch.at_zero hg,LocalTurn.box,hb,
    Patch.base_hamiltonian,ev_add,ev_smul,Flow.ev_negative,Complex.add_re,
    Complex.neg_re,Complex.re_ofReal_mul] at hh
  unfold Patch.cost
  linarith only [hh]

theorem variation_physical {φ : Ket Y} {u t : ℝ} (hu : 0 < u)
    (hg : Ground Γ ω t u ψ) (hn : mass φ = 1) (hf : Half ω φ)
    (hm : 0 ≤ m) (hd : (G : Set ι).PairwiseDisjoint D)
    (hW : ∀ j ∈ G, (W j).IsHermitian ∧ ‖W j‖ ≤ m ∧ WithinSites (D j) (W j))
    (hz : ∀ j ∈ G, Drops he (t/u) m (D j) (W j) z) :
    t^2/u * (G.card*z + ∑ j ∈ G, (ev φ (W j)).re) ≤ energy Γ ω t u φ - energy Γ ω t u ψ := by
  have hh := variation_cost (Electron.Record.Cube.Rates.normalize hu hg) hn
    (all_nearby (he:=he) hm hd hW).1 (many_drops hm hd hW hz)
  rw [ev_sum,Complex.re_sum,Patch.cost_units hu hf,le_div_iff₀ hu] at hh
  refine le_trans (le_of_eq ?_) hh
  field_simp

end Seed
end Hubbard
