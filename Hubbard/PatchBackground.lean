module

public import Hubbard.SpinPolicy
public import Hubbard.LocalPenalty
public import Hubbard.Halo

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

theorem bad_inside {i : Y} (hi : i ∈ J) : Support.In ω J (bad i) := by
  rw [bad_eq ω]
  have h := Support.occ ω hi
  exact ((Support.identity ω J).sub ((h true).add (h false))).add (((h true).mul (h false)).scale _)

theorem gen_inside {i j : Y} (hi : i ∈ J) (hj : j ∈ J) :
    Support.In ω J (gen ω i j) := by
  have ht : Support.In ω J (transfer ω i j) := by
    intro u v s t hu hv
    rw [Exchange.transfer]
    apply Commute.sum_left
    exact fun d _ => ((Support.bil ω hi hj d d).add (Support.bil ω hj hi d d)) _ _ s t hu hv
  intro u v s t hu hv
  exact (gen_built ω i j _ (bad_inside hi _ _ s t hu hv).symm
    (bad_inside hj _ _ s t hu hv).symm (ht _ _ s t hu hv).symm).symm

theorem contact_inside (he : Even (L+3)) (S : Finset (Bond L)) (I : Finset Y) :
    Support.In ω (Halo.grow I 1) (part he (contact he S I) (gen ω)) := by
  intro u v s t hu hv
  apply Commute.sum_left
  intro e he'
  obtain ⟨_,_,hi,hj,_,hs⟩ := Halo.enlarge he (Halo.self I 0) (mem_inter.mp he').2
  exact gen_inside (hs hi) (hs hj) _ _ s t hu hv

theorem quiet (hw : WithinSites J A) (hd : Disjoint J (Halo.grow I 1))
    (S : Finset (Bond L)) (r : ℝ) (he : Even (L+3)) :
    Commute A (forward he (contact he S I) r) :=
  ((hw hd (contact_inside he S I)).symm.smul_right r).exp_right

theorem joint_background (hw : WithinSites J A) (hd : Disjoint J (Halo.grow I 1))
    (ha : A.IsHermitian) (hv : Decode Γ ω V) (hf : ∀ i, f i ∈ I)
    {T : Op (Site N)} (ht : T.IsHermitian) (S : Finset (Bond L)) (r : ℝ) :
    Joint (change he (S \ contact he S I) r A) (play (innerMap f) V T) (best T) := by
  apply (highest_best ht).joint (f:=innerMap f) hv.unit (peak_pressure (change_adj _ _ _ ha))
  intro i b
  change Commute (act V (ladder (up Y (f i)) b)) _
  rw [hv.letters]
  have h : Disjoint J ({f i} : Finset Y) :=
    hd.mono_right (singleton_subset_iff.mpr (Halo.self I 1 (hf i)))
  have hb := letter_bath he (hf i) b S r 0 0 (by simp)
  have hz : awayField I (0:Y → ℝ) = 0 := by ext; simp [awayField]
  rw [bath,hz] at hb
  exact hb.add_right ((hw h (up_support he (f i) b)).smul_right _)

def allowed (m c : ℝ) := m + 130 + c*8
def turnCost (m c : ℝ) := LocalTurn.cost c (allowed m c)

theorem modified_turn (hw : WithinSites J A) (hd : Disjoint J (Halo.grow I 1))
    (hn : mass ψ = 1) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hs : Sparse ψ (allowed m (contact he S I).card * r)) :
    let C := contact he S I
    |(ev (forward he C r *ᵥ ψ) (change he S r A)).re -
      ((ev ψ (change he (S \ C) r A)).re +
        2*r^2 * (ev ψ (part he C (effective ω Γ))).re)| ≤ turnCost m C.card * r^3 := by
  let C := contact he S I
  have hx := box_rotation he (show C ⊆ S from inter_subset_left) hn hr
    (by unfold allowed; positivity : 0 ≤ allowed m C.card) hs (le_refl (0:ℝ))
    (by simp [Fields] : Fields r 0 (0:Y → ℝ) 0)
  have heq : ev (forward he C r *ᵥ ψ) A = ev ψ A := by
    rw [ev_post,show (forward he C r)ᴴ * A * forward he C r = A from
      (forward_gate he C r).fixed (quiet hw hd S r he)]
  change |(ev (forward he C r *ᵥ ψ) (change he S r A)).re - _| ≤ _
  simp only [change,ev_add,ev_smul,heq,Complex.add_re]
  rw [show ∀ a b c d : ℝ, a+b-(c+b+d) = a-(c+d) from by intros; ring]
  simpa only [turnCost,totalCost,mul_zero,add_zero] using hx

def Match (he : Even (L+3)) (C : Finset (Bond L)) (P : Operator Y) (b : ℝ) :=
  ∀ φ : Ket Y, mass φ = 1 →
    |2*(ev φ (part he C (effective ω (squareBox he)))).re - (ev φ P).re| ≤ b

variable {b : ℝ}

theorem compare_bottom (hw : WithinSites J A) (hd : Disjoint J (Halo.grow I 1))
    (hA : Nearby he A m) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hv : Decode Γ ω V) (hf : ∀ i, f i ∈ I)
    (hM : Match he (contact he S I) (play (innerMap f) V (top he')) b) :
    let C := contact he S I
    pressure (change he (S \ C) r A) + r^2 * (best (top he') - b) -
      turnCost m C.card * r^3 ≤ pressure (change he S r A) := by
  let C := contact he S I
  obtain ⟨φ,hφ,hx,hp⟩ := (joint_background hw hd hA.1 hv hf (top_adj he') S r).2
  have hs : Sparse φ (allowed m C.card * r) := fun i =>
    (hA.sparse hm hr (S:=S \ C) ⟨hφ,hx⟩ i).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hr)
  have hu := (abs_le.mp (modified_turn hw hd hφ hm hr (S:=S) (he:=he) hs)).1
  have hh := (peak_pressure (change_adj he S r hA.1)).test
    ((act_norm (forward_gate he C r) φ).trans hφ)
  have ht := (abs_le.mp (hM φ hφ)).1
  dsimp only
  linarith only [hh,hu,hx,mul_le_mul_of_nonneg_left ht (sq_nonneg r),
    congrArg (fun x : ℝ => r^2*x) hp]

end Seed
end Hubbard
