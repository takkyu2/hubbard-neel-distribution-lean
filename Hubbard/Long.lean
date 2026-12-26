module

public import Hubbard.Orbitals

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Signal
open Cube.Polynomial
open TimedInput

variable {L k H n M : ℕ} {he : Even (L+3)}
    {t e T τ R ε η r d A C ξ : ℝ}
    {K : Kit (2*(H*n)) n τ} {Y : Finset (Site L)}

def cap (K : Kit (2*(H*n)) n τ) (t T η ξ : ℝ) (M : ℕ) :=
  16*(M:ℝ) * ((2*(H*n):ℕ)*K.h.val) + (16*(T*speed t 1 1)+68*η)*(2*ξ)

theorem Setting.size_bounds (s : Setting K k t T R ε η r d) :
    0 ≤ T ∧ 0 ≤ η*ε*(τ*1/2) ∧ η*ε*(τ*1/2) ≤ 1 := by
  have h1 := s.scale.hp
  have h2 := s.scale.he
  have h3 := s.scale.hη
  refine ⟨by linarith only [h1,s.scale.ha,s.time],by positivity,?_⟩
  have hη : η ≤ 1 := by linarith [s.scale.hη']
  have hε : ε ≤ 1 := by linarith [s.scale.he']
  have ht : τ*1/2 ≤ 1 := by linarith [s.scale.hc]
  exact (mul_le_of_le_one_right (by positivity) ht).trans
    ((mul_le_of_le_one_right h3 hε).trans hη)

theorem Setting.budgets (s : Setting K k t T R ε η r d) (C : ℝ) :
    0 ≤ labor K t C ∧ 0 ≤ miss K t R ε r d C := by
  have h1 := s.scale.hp
  have h2 := s.scale.he
  have h3 := s.hop
  have h4 := s.pos
  have h5 := s.radius
  have h6 := s.pos.trans s.width
  have h7 : 0 < R := lt_trans (by positivity) s.scale.ha
  constructor
  · unfold labor allowance Cube.overhead
    positivity
  unfold miss resolution loss Cube.remainder
  dsimp only
  positivity

theorem Setting.fee_limit (s : Setting K k t T R ε η r d)
    {a : Field (Site L)} (hy : Y.card ≤ M)
    (ha : Signal.weight a ≤ 2*ξ) :
    tariff t 1 T η a Y (2*(H*n)) K.h.val ≤ cap K t T η ξ M := by
  have h1 := s.scale.hη
  have h2 := s.size_bounds.1
  have h3 := speed_nonneg 1 t 1
  have h4 := s.pos
  simp only [tariff,cap,abs_one,mul_one,budget]
  gcongr



variable (he : Even (L+3)) (e : ℝ)
local notation "Λ" => squareBox he
local notation "ω" => spinOrder (Site L)
local notation "Wg" => shiba Λ ω
variable {x y : Site L} {q : ℕ} {l : List (Phase (Site L))}
    {P : Operator (Site L)}

omit [Fintype X] in
theorem list_locality {a : Field X} {l : List (Phase X)} {Y : Finset X}
    (h : Local (l.map Phase.site).toFinset a) (hm : ∀ j ∈ l, j.site ∈ Y) : Local Y a := by
  intro p hp
  refine h p (fun hh => hp ?_)
  obtain ⟨j,hj,hj'⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
  exact hj' ▸ hm j hj

theorem Setting.long (s : Setting K k t T R ε η r d)
    (hy : Y.card ≤ M) (hw : Current.Walk Λ Y x y q)
    {g : List (Site L)} (hg : ∀ i ∈ g, i ∈ Y) (hk : g.length ≤ k) (hN : 4*q+1+g.length ≤ H)
    (hl : SlimList l (η*ε*(τ*1/2))) (hm : ∀ j ∈ l, j.site ∈ Y)
    (ha : amplitude l ≤ ξ) :
    Recovers he Y t 1 e T K.script
      (act Wgᴴ (Cube.monomial ω x y g * (l.map (Phase.op ω)).prod))
      (labor K t (cap K t T η ξ M)) (miss K t R ε r d (cap K t T η ξ M)) := by
  obtain ⟨_,hb,hb'⟩ := s.size_bounds
  obtain ⟨I,f,c,a,hc,hp,heq⟩ := expand_list Λ hl hb hb'
  have hr i := s.recover he e (C:=cap K t T η ξ M) hw hg hk hN (a:=a i)
    (list_locality (hp i).1 hm)
    (hp i).2.1 (s.fee_limit hy ((hp i).2.2.trans (by linarith)))
  rw [(shiba_gate Λ ω).adj.act_mul,heq,Finset.mul_sum]
  simp only [mul_smul_comm]
  simpa only [← Finset.sum_mul,hc,one_mul] using Recovers.join c hr

theorem Setting.attach (s : Setting K k t T R ε η r d)
    (hy : Y.card ≤ M) (hw : Current.Walk Λ Y x y q)
    (hP : Cube.Polynomial ω (Cube.away Y x y) P k A) (hN : 4*q+1+k ≤ H)
    (hl : SlimList l (η*ε*(τ*1/2))) (hm : ∀ j ∈ l, j.site ∈ Y)
    (ha : amplitude l ≤ ξ) :
    Recovers he Y t 1 e T K.script
      (act Wgᴴ (Current.twist ω x y * (P * (l.map (Phase.op ω)).prod)))
      (A*labor K t (cap K t T η ξ M)) (A*miss K t R ε r d (cap K t T η ξ M)) := by
  obtain ⟨I,f,g,c,hg,hc,rfl⟩ := hP
  have hr i := s.long he e hy hw (g:=g i) (fun j hj => ((hg i).2 j hj).1)
    (hg i).1 ((Nat.add_le_add_left (hg i).1 _).trans hN) hl hm ha
  have hq := Recovers.join c hr
  simp only [← Finset.sum_mul] at hq
  rw [← mul_assoc (Current.twist ω x y),Finset.mul_sum,Finset.sum_mul,act_sum]
  simp only [mul_smul_comm,smul_mul_assoc,act_smul]
  have hp := s.budgets (cap K t T η ξ M)
  exact hq.mono (mul_le_mul_of_nonneg_right hc hp.1) (mul_le_mul_of_nonneg_right hc hp.2)


end Signal
end Record
end Hubbard.Electron
