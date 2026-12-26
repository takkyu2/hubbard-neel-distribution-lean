module

public import Hubbard.Inflated

@[expose] public section
noncomputable section
open Classical Set Filter Topology
namespace Hubbard.ChargeFlow

variable {q n k N : ℕ} {T P r u : ℝ}

def room (n k : ℕ) := (2:ℝ)^k / (2:ℝ)^n

theorem room_pos (n k : ℕ) : 0 < room n k := by unfold room;positivity

theorem room_large (h : n ≤ k) : 1 ≤ room n k := by
  rw [room,one_le_div (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) h

theorem room_floor (h : n ≤ N) (k : ℕ) : 1/(2:ℝ)^N ≤ room n k :=
  div_le_div₀ (by positivity) (one_le_pow₀ (by norm_num)) (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

theorem room_step (n k j : ℕ) : room n (k+j) = room n k * 2^j := by
  rw [room,room,pow_add];ring

structure Budget (N : ℕ) (T P r u : ℝ) : Prop where
  buffer : 0 ≤ T
  price : 0 ≤ P
  slow : 0 ≤ u
  small : |r| * P ≤ 1/64
  deep : Real.exp (-T/4) ≤ |r| * P * (1/2^N)
  narrow : 128 * u * (|r| * P)^2 ≤ 1

theorem Budget.estimate (h : Budget N T P r u) (hn : n ≤ N) (k : ℕ) :
    Real.exp (-T/4) + (4*(|r| * P))^(N+1) + 8*(|r| * P)*room n k ≤
      16*(|r| * P)*room n k := by
  have ha := mul_nonneg (abs_nonneg r) h.price
  have hp := h.deep.trans (mul_le_mul_of_nonneg_left (room_floor hn k) ha)
  have hc := (pow_le_pow_left₀ (show 0 ≤ 4*(|r| * P) by positivity)
    (show 4*(|r| * P) ≤ 1/2 by linarith [h.small]) N)
  rw [div_pow,one_pow] at hc
  rw [pow_succ]
  linarith only [hp,mul_le_mul_of_nonneg_right (hc.trans (room_floor hn k)) ha,
    mul_nonneg ha (room_pos n k).le]

theorem Budget.spend (h : Budget N T P r u) (k n : ℕ) :
    u * (|r| * P) * (32*(|r| * P)*room n (k+1)) ≤ room (n+1) k := by
  have he : room n (k+1) = 4 * room (n+1) k := by unfold room;rw [pow_succ,pow_succ];ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right h.narrow (room_pos (n+1) k).le]

theorem Budget.pay (h : Budget N T P r u) (n k : ℕ) :
    32*(|r| * P)*room n k ≤ room n k :=
  mul_le_of_le_one_left (room_pos ..).le (by linarith [h.small])

end Hubbard.ChargeFlow
