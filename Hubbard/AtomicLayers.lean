module

public import Hubbard.HopGrowth
public import Hubbard.WeakSpin

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
open Mask
variable {o} {G : Lattice X} {d m n : ℕ}

variable {b b' c : ℝ}

open ChargeFlow Support
variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {Y Ω : Finset (Site L)} {V : Operator (Site L)} {p : Site L}
local notation "Λ" => squareBox he



/-- With the left end singly occupied, a parity homogeneous circuit can
only lower the atomic energy. Its gap counts the sites whose parity it flips. -/
theorem Circuit.left_level (h : Circuit o G S d A) :
    ∃ k : ℕ, k ≤ S.card ∧ Level (Charge.clean S * A) (-(k:ℤ)) := by
  let F := S.filter fun i => ¬Commute (bad i) A
  have hb (i : X) : bracket (bad i) (Charge.clean S * A) =
      if i ∈ F then -(Charge.clean S * A) else 0 := by
    split
    next hf =>
      obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hf
      have hx := (h.boundary.1 i).resolve_left hc
      have he : Charge.clean S * bad i = 0 :=
        (clean_aligned S i).eq.symm.trans (clean_bad hi)
      have ha := congrArg (Charge.clean S * ·) hx
      rw [mul_add,← mul_assoc,he,zero_mul,zero_add] at ha
      rw [bracket,← mul_assoc,clean_bad hi,zero_mul,zero_sub,mul_assoc,ha]
    next hf =>
      have hc : Commute (bad i) A := by
        by_cases hi : i ∈ S
        · exact of_not_not fun hn => hf (Finset.mem_filter.mpr ⟨hi,hn⟩)
        exact away_local h.boundary.2.2 hi
      exact sub_eq_zero.mpr ((clean_aligned S i).mul_right hc)
  refine ⟨F.card,Finset.card_filter_le ..,?_⟩
  rw [Level,count,sum_bracket]
  simp only [hb,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,Int.cast_neg,
    Int.cast_natCast,neg_smul,smul_neg,Nat.cast_smul_eq_nsmul]



theorem endpoints (h : Ω ⊆ Halo.grow Y n) {a : Bond L} (ha : a ∈ touch he Ω) :
    a.1 ∈ Halo.grow Y (n+1) ∧ tip Λ a ∈ Halo.grow Y (n+1) := by
  obtain ⟨U,_,h1,h2,_,hs⟩ := Halo.enlarge he h ha
  exact ⟨hs h1,hs h2⟩

theorem nested_grow (he : Even (L+3)) (ω : Ordering (Site L)) (hp : p ∈ Halo.grow Y n)
    (w : Path L) :
    Spend ω Λ (Halo.grow Y (n+w.length)) w.length (nested ω Λ p w) (24^w.length) := by
  induction w with
  | nil => rw [List.length_nil,pow_zero];exact (Circuit.lowering hp).spend
  | cons a w ih =>
    by_cases h : a.1 ∈ touch he (Halo.grow Y (n+w.length))
    · obtain ⟨hx,hy⟩ := endpoints (Finset.Subset.refl _) h
      have hh := (piece_price (o:=ω) hx hy (multiplicity_pos Λ a.1.1 a.1.2) a.2).comm
        (ih.mono (Halo.grow_mono _ (Nat.le_succ _)))
      rw [Nat.add_comm 1] at hh
      rw [List.length_cons,← Nat.add_assoc,pow_succ']
      exact hh.bound (by norm_num)
    have h₁ : a.1.1 ∉ Halo.grow Y (n+w.length) := fun g =>
      h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl g⟩)
    have h₂ : tip Λ a.1 ∉ Halo.grow Y (n+w.length) := fun g =>
      h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr g⟩)
    have hz : nested ω Λ p (a::w) = 0 :=
      sub_eq_zero.mpr (remote_piece ih.local_support h₁ h₂ a.2).symm
    rw [hz]
    exact Spend.zero.bound (by positivity)



theorem near_support (he : Even (L+3)) (h : Support.In ω Ω V) :
    around he ω V (touch he Ω) := by
  intro a ha
  have hx : a.1 ∉ Ω := fun g => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl g⟩)
  have hy : tip (squareBox he) a ∉ Ω := fun g => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr g⟩)
  symm
  exact Commute.sum_right _ _ _ fun s _ =>
    (h _ _ s s hx hy).add_right (h _ _ s s hy hx)

theorem ad_on_level (he : Even (L+3)) (r e : ℝ)
    (h : Support.In ω Ω V) {k : ℤ} (hk : Level V k) :
    bracket (K he ω r e) V =
      ((k:ℝ)/2) • V - r • ∑ a ∈ touch he Ω, bracket (Exchange.transfer ω a.1 (tip (squareBox he) a)) V := by
  have hx : Commute ((e:ℂ) • (1:Operator (Site L))) V := (Commute.one_left _).smul_left _
  rw [K,centered_eq,Current.left_sub,Current.left_sub,
    show bracket ((e:ℂ) • (1:Operator (Site L))) V = 0 from sub_eq_zero.mpr hx,sub_zero,
    hk.energy,show (k:ℂ)/2 = (((k:ℝ)/2:ℝ):ℂ) by push_cast;rfl,Complex.coe_smul,
    Current.left_smul,Complex.coe_smul,← sum_transfer ω (squareBox he),Exchange.sum,sum_bracket]
  congr 2
  exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha =>
    sub_eq_zero.mpr (near_support he h a ha)).symm



theorem Circuit.hop_comm (h : Circuit ω Λ (Halo.grow Y n) d V)
    {a : Bond L} (ha : a ∈ touch he (Halo.grow Y n)) :
    Spend ω Λ (Halo.grow Y (n+1)) (d+1)
      (bracket (Exchange.transfer ω a.1 (tip Λ a)) V) 8 := by
  obtain ⟨hx,hy⟩ := endpoints (Finset.Subset.refl _) ha
  have hh := (step_price hx hy (multiplicity_pos Λ a.1 a.2)).comm
    (h.mono (Halo.grow_mono _ (Nat.le_succ _))).spend
  rw [Nat.add_comm 1] at hh
  exact hh.bound (by norm_num)


end Charge
end Hubbard.Electron
