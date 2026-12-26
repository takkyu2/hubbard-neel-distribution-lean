module

public import Hubbard.ShortKick
public import Hubbard.EndpointRate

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Operator (Site L) →L[ℝ] E} {T r e R J : ℝ} {q : ℕ}

variable {δ : ℝ}

variable {a : Bond L} {x₀ y₀ : Site L}

open Set
variable {N : ℕ} {u P : ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] E}
local notation "H₀" => K he ω r e
local notation "Hs" => spinGenerator he ω

variable {v t : ℝ} {f g : ℝ → E}

variable {U : Operator (Site L)} {l j₀ : ℕ}
  {F : ℝ → Operator (Site L) →L[ℝ] Operator (Site L) →L[ℝ] E}

open scoped ComplexOrder
variable {s₀ t₀ : ℝ}
  {Ψ : Operator (Site L) →L[ℝ] E}

variable {ξ : ℝ} {D : Operator (Site L)}

variable {M : ℕ}



structure Flash (he : Even (L+3)) (ω : Ordering (Site L)) (Ω : Finset (Site L))
    (ξ r e : ℝ) (D : Operator (Site L)) (Z : ℝ → Operator (Site L) →L[ℝ] E) : Prop where
  unit : ∀ s ∈ Icc 0 2, ∀ {d V}, Spend ω (squareBox he) Ω d V 1 → ‖Z s V‖ ≤ 1
  flow : ∀ s ∈ Icc 0 2, ∀ {d V}, Spend ω (squareBox he) Ω d V 1 →
    HasDerivAt (fun z => Z z V) (Z s (ξ • kick (K he ω r e) D V)) s

theorem moved_inside (hv : v ∈ Icc 0 1) (ht : t ∈ Icc 0 1) : v+t ∈ Icc (0:ℝ) 2 :=
  ⟨add_nonneg hv.1 ht.1, (add_le_add hv.2 ht.2).trans (by norm_num)⟩

theorem Flash.shift (hf : Flash he ω Ω ξ r e D Z) (hv : v ∈ Icc 0 1)
    (hV : Spend ω (squareBox he) Ω d V 1) (t : ℝ) (ht : t ∈ Icc 0 1) :
    HasDerivAt (fun z => Z (v+z) V) ((1/2:ℝ) • Z (v+t) ((2*ξ) • kick H₀ D V)) t := by
  have hh := (hf.flow _ (moved_inside hv ht) hV).scomp t ((hasDerivAt_id' t).const_add v)
  rw [← map_smul,smul_smul,show (1/2:ℝ)*(2*ξ)=ξ by ring]
  simpa only [Function.comp_def,one_smul] using! hh



theorem Flash.probe (hf : Flash he ω (Halo.grow Y M) ξ r e D Z)
    (hξ : 0 ≤ ξ) (hb : 2*ξ * kickCost (Halo.grow Y M) r ≤ 1)
    (hv : v ∈ Icc 0 1) (hn : n+N ≤ M)
    (hD : Spend ω Λ (Halo.grow Y n) 0 D 2) (hV : Spend ω Λ (Halo.grow Y n) d V 1)
    (p : Probe N) : ‖p.read (fun z => Z (v+z) V)‖ ≤ 1 / 2^N := by
  induction N generalizing n d V with
  | zero =>
    rw [pow_zero,div_one]
    exact p.read_bound zero_le_one fun t ht =>
      hf.unit _ (moved_inside hv ht) (hV.mono (Halo.grow_mono Y hn))
  | succ N ih =>
    have hs : n ≤ M := by omega
    refine p.lift (hf.shift hv (hV.mono (Halo.grow_mono Y hs))) fun p' => ?_
    rw [p'.scale,norm_smul,Real.norm_of_nonneg (by norm_num)]
    have hh := ih (n := n+1) (by omega) (hD.mono (Halo.grow_mono Y (Nat.le_succ n)))
      (short_kick hξ hs hb hD hV e) p'
    rw [pow_succ,show (1:ℝ)/(2^N*2) = 1/2*(1/2^N) by ring]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)



def flashErr (N : ℕ) := Grid.count N * (1/2^(N+1))

theorem Flash.first (hf : Flash he ω (Halo.grow Y M) ξ r e D Z)
    (hξ : 0 ≤ ξ) (hb : 2*ξ * kickCost (Halo.grow Y M) r ≤ 1)
    (hv : v ∈ Icc 0 1) (hn : n+N+1 ≤ M)
    (hD : Spend ω Λ (Halo.grow Y n) 0 D 2) (hV : Spend ω Λ (Halo.grow Y n) d V 1)
    (hc : ∀ z ∈ Icc 0 1, ‖Z (v+z) V‖ ≤ c) :
    ξ * ‖Z v (kick H₀ D V)‖ ≤ flashErr N + Grid.fee N * c := by
  have hs : n ≤ M := by omega
  have hg := hf.shift hv (hV.mono (Halo.grow_mono Y hs))
  have hq : ∀ p' : Probe N, ‖p'.read
      (fun t => (1/2:ℝ) • Z (v+t) ((2*ξ) • kick H₀ D V))‖ ≤ 1/2^(N+1) := by
    intro p'
    rw [p'.scale,norm_smul,Real.norm_of_nonneg (by norm_num)]
    have hh := hf.probe hξ hb hv (n := n+1) (by omega)
      (hD.mono (Halo.grow_mono Y (Nat.le_succ n))) (short_kick hξ hs hb hD hV e) p'
    rw [pow_succ,show (1:ℝ)/(2^N*2) = 1/2*(1/2^N) by ring]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  have hx := (norm_le_norm_sub_add _ _).trans (add_le_add (Grid.recover hg hq)
    (Grid.estimate_bound N hc))
  rwa [add_zero,← map_smul,smul_smul,show (1/2:ℝ)*(2*ξ)=ξ by ring,
    map_smul,norm_smul,Real.norm_of_nonneg hξ] at hx


end Charge
end Hubbard.Electron
