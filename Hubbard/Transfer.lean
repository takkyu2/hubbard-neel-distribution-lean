module

public import Hubbard.Grouping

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
open Pieces Script
variable {L j m p : ℕ} {he : Even (L+3)}
    {t u e T r b c B C h : ℝ} {D I : Type} [Fintype I] {w : Script D}
    {Z : I → Finset (Site L)} {V : I → Operator (Site L)}

local notation "ω" => spinOrder (Site L)
local notation "Λ" => squareBox he
local notation "Wg" => shiba Λ ω



theorem across [Fintype D] {ψ φ : Ket (Site L)} {N : ℕ} (hu : 0 < u)
    (hg : Ground Λ ω t u ψ) (hf : Half ω φ) (hn : mass φ = 1)
    (hm : ∀ i, (Z i).card ≤ m) (hp : ∀ x, (Cube.labels Z x).card ≤ p)
    (hN : m*(2*j+1)^2*p < N) (a : Tariff t u T r B C b c (N*h) w)
    (hv : ∀ i, Blend he (Z i) t u (energy Λ ω t u ψ) T w (V i) b c) :
    h * |(ev φ (Complex.I • ∑ i, V i)).re| ≤
    Fintype.card I * (Flip.price j r (r+B) C/N) +
      duration w * (energy Λ ω t u φ - energy Λ ω t u ψ) := by
  obtain ⟨f,hf'⟩ := colors hm hp j hN
  have hn' : 0 < N := (Nat.zero_le _).trans_lt hN
  have hh := nonneg_of_mul_nonneg_right a.field (show (0:ℝ) < N by exact_mod_cast hn')
  have heq {J : Type} [Fintype J] (P : J → Operator (Site L)) :
      (ev φ (Complex.I • ∑ i, P i)).re = ∑ i, (ev φ (Complex.I • P i)).re := by
    rw [Finset.smul_sum,ev_sum,Complex.re_sum]
  rw [heq]
  refine over_fibers hn' f _ hh (fun z => ?_)
  rw [← heq (fun i : {i // f i = z} => V i)]
  exact spread_form hu hg hf hn (hf' z) a (fun i => hv i.val)



theorem Tariff.make {W d : ℝ} (hT : T * speed t u 1 ≤ 1/2)
    (hw : duration w + duration w/2 ≤ T)
    (hd : 0 < d) (hW : 1 ≤ W) (hb : b ≤ W) (hc : c ≤ d*W) (hs : 16*(d*W) ≤ 1) :
    Tariff t u T (8*(d*W)) (8*(d*W)) ((8*(d*W))^2) b c d w := by
  have hv : 0 < d*W := mul_pos hd (by linarith)
  refine ⟨hT,hw,hd.le,?_,?_,?_,by positivity,by linarith,by positivity,by positivity⟩
  · apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hd.le)
        (show (0:ℝ) ≤ 2 by norm_num)) (Real.exp_pos _).le)
    nlinarith only [mul_lt_mul_of_pos_left Real.exp_one_lt_three hv,hv]
  · linarith [mul_le_mul_of_nonneg_left hb hd.le]
  have hl : d ≤ d*W := le_mul_of_one_le_right hd.le hW
  have hz := mul_le_mul_of_nonneg_right hl hv.le
  nlinarith only [mul_le_mul_of_nonneg_left hc hd.le,hz,sq_pos_of_pos hv]

theorem cost {W : ℝ} {N : ℕ}
    (hn : 0 < N) (hh : 0 < h) (hW : 1 ≤ W) (hj : 1 ≤ h*8^j) :
    let r := 8*(N*h*W)
    Flip.price j r (r+r) (r^2)/N ≤ h^2 * (4096*N*W^2) := by
  let r := 8*(N*h*W)
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hr : h ≤ r := by
    have h₁ := le_mul_of_one_le_left hh.le hn'
    have h₂ := le_mul_of_one_le_right (hh.le.trans h₁) hW
    unfold r; linarith
  have hr' := hh.trans_le hr
  have he : 2/8^j ≤ 2*h := (div_le_iff₀ (by positivity)).mpr (by linarith)
  change Flip.price j r (r+r) (r^2)/N ≤ _
  rw [div_le_iff₀ (by positivity),Flip.price]
  have he' : 2/8^j + 6*r ≤ 8*r := by linarith
  calc
    _ ≤ 3*(r^2+8*r*(r+r))+6*r^2 := by gcongr
    _ ≤ 64*r^2 := by nlinarith [sq_nonneg r]
    _ = _ := by unfold r; ring



open TimedInput
theorem transfer {ψ φ : Ket (Site L)} {N k H n : ℕ}
    {τ R ε η d v A ξ W : ℝ} {K : Kit (2*(H*n)) n τ}
    (hg : Ground Λ ω t 1 ψ) (hf : Half ω φ) (hn : mass φ = 1)
    (hm : ∀ i, (Z i).card ≤ m) (hp : ∀ x, (Cube.labels Z x).card ≤ p)
    (hN : m*(2*j+1)^2*p < N) (s : Setting K k t T R ε η v d)
    (hw : 12*τ ≤ T) (hh : 0 < h) (hW : 1 ≤ W) (hj : 1 ≤ h*8^j)
    (hs : 16*(N*h*W) ≤ 1)
    (hb : A*labor K t (cap K t T η ξ m) ≤ W)
    (hc : A*miss K t R ε v d (cap K t T η ξ m) ≤ N*h*W)
    (hv : ∀ i, Family Λ (Z i) k H (η*ε*(τ*1/2)) ξ A (V i)) :
    h * |(ev φ (Complex.I • ∑ i, V i)).re| ≤
    Fintype.card I * (h^2 * (4096*N*W^2)) +
      8*τ * (energy Λ ω t 1 φ - energy Λ ω t 1 ψ) := by
  have hn' : 0 < N := (Nat.zero_le _).trans_lt hN
  have ht : duration K.script + duration K.script/2 ≤ T := by rw [K.time]; linarith
  have hp' := Tariff.make s.scale.hR ht (by positivity) hW hb hc hs
  have hz := across zero_lt_one hg hf hn hm hp hN hp'
    (fun i => s.family he _ (hm i) (hv i))
  rw [K.time] at hz
  exact hz.trans (add_le_add (mul_le_mul_of_nonneg_left (cost hn' hh hW hj) (by positivity)) le_rfl)


end Signal
end Record
end Hubbard.Electron
