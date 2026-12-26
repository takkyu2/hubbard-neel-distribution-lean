module

public import Hubbard.Horizon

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
open TimedInput Cube.Rates
namespace Bounds
variable {k H n M b j : ℕ} {A t h x y z s τ T R ε η ξ C : ℝ}
    {K : Kit (2*(H*n)) n τ}



open Cube.Choice
variable (a : Horizon k n x y z s) (w : Range H n M b j 1 t h x y z)
include a w



theorem assemble :
    ∃ K : Kit (2*(H*n)) n (Real.exp (-45*s)),
      K.h.val = Cube.Choice.step H n (Real.exp y) ∧
      Setting K k t (Real.exp (-30*s)) (Real.exp (-35*s)) (Real.exp (-10*s))
        (Real.exp (-30*s)) (radius H) (width H n) := by
  have he := Real.exp_pos y
  have hp := step_pos H n he
  have hn : 0 < n := by
    by_contra! hn
    have hz := a.accuracy
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_mul] at hz
    linarith [w.x_pos]
  have hm : ((2*(H*n):ℕ):ℝ)*Cube.Choice.step H n (Real.exp y)/2 ≤ Real.exp (-45*s) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply (Cube.Choice.duration H n he).trans
    apply (one_div_le_one_div_of_le he (show Real.exp y ≤ 1280*Real.exp y by linarith)).trans
    rw [one_div,← Real.exp_neg,Real.exp_le_exp]
    linarith [a.pos,a.tall]
  refine ⟨⟨⟨_,hp.le⟩,Real.exp_pos _,hn,hm⟩,rfl,?_⟩
  have hb := Real.one_le_exp w.y_pos.le
  have hc := mesh H n w.hop w.upper hb
  refine ⟨?_,a.temporal.2.1,a.run w.hop w.upper le_rfl,w.hop,w.upper,
    a.rate H w.hop w.upper,by simpa using hc.cell,pos H,hp,step_lt H n hb,range H n⟩
  exact ⟨zero_lt_one,Real.exp_pos _,a.temporal.2.2,
    by linarith [a.small (by norm_num : (-45:ℝ) ≤ -1)],Real.exp_pos _,
    by linarith [a.small (by norm_num : (-10:ℝ) ≤ -1)],(Real.exp_pos _).le,
    by linarith [a.small (by norm_num : (-30:ℝ) ≤ -1)],a.run w.hop w.upper (by omega),hn⟩



theorem cap_bound (hk : K.h.val = Cube.Choice.step H n (Real.exp y)) :
    cap K t (Real.exp (-30*s)) (Real.exp (-30*s)) (Real.exp (109*s)) M ≤ z := by
  have h₀ : 16*(M:ℝ)*((2*(H*n):ℕ)*K.h.val) ≤ 1 := by
    have hh := Real.exp_pos y
    rw [hk,Nat.cast_mul,Nat.cast_ofNat,mul_assoc 2]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Cube.Choice.duration H n hh)
        (show (0:ℝ) ≤ 2 by norm_num)) (by positivity)) ?_
    field_simp
    linarith [w.sites]
  have h₁ : speed t 1 1 ≤ 640 := by simpa only [Nat.cast_one,show (320:ℝ)*(1+1) = 640 by norm_num] using speed_max w.hop w.upper 1
  have h₂ : 20616 ≤ Real.exp (2*s) := by
    rw [two_mul,Real.exp_add]
    nlinarith [a.threshold]
  have h₃ : (16*(Real.exp (-30*s)*speed t 1 1)+68*Real.exp (-30*s))*(2*Real.exp (109*s)) ≤
      Real.exp (81*s) := by
    apply le_trans _ (show 20616*Real.exp (79*s) ≤ Real.exp (81*s) from
      (times (by norm_num) h₂ le_rfl).trans_eq (by congr 1;ring))
    rw [show 79*s = -30*s+109*s by ring,Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ Real.exp (-30*s)*Real.exp (109*s) by positivity)]
  have hs : 1 ≤ s := by linarith [a.large,Nat.cast_nonneg (α:=ℝ) k]
  exact (split (h₀.trans (Real.one_le_exp (le_refl 0))) h₃
    (w:=82*s) (by linarith) (by linarith)).trans a.wide



omit a w in
theorem family_mono {G : Lattice X} {Y : Finset X} {V : Operator X}
    {d e f g : ℝ} (hd : d ≤ e) (hf : f ≤ g) (hA : Family G Y k H d f A V) :
    Family G Y k H e g A V := by
  obtain ⟨I,F,v,z,hv,hz,rfl⟩ := hA
  refine ⟨I,F,v,z,fun i => ?_,hz,rfl⟩
  have h := hv i
  exact ⟨h.path,h.sites,h.sites',h.short,h.length,
    ⟨h.fine.1,fun j hj => ⟨(h.fine.2 j hj).1,((h.fine.2 j hj).2).trans hd⟩⟩,h.total.trans hf⟩



theorem finite_form {L : ℕ} (he : Even (L+3))
    (hA : 0 ≤ A) (hA' : A ≤ Real.exp z)
    {ψ : Ket (Site L)} (hg : Ground (squareBox he) (spinOrder _) t 1 ψ)
    {I : Type} [Fintype I] (Z : I → Finset (Site L)) (V : I → Operator (Site L))
    (hv : ∀ i, Family (squareBox he) (Z i) k H (Real.exp (-86*s)) (Real.exp (109*s)) A (V i))
    (hp : ∀ u, (Cube.labels Z u).card ≤ b) (hm : ∀ i, (Z i).card ≤ M)
    {φ : Ket (Site L)} (hf : Half (spinOrder _) φ) (hn : mass φ = 1) :
    h * |(ev φ (Complex.I • ∑ i, V i)).re| ≤
      Fintype.card I*h^2*Real.exp (71*z) + 8*Real.exp (-45*s) *
        (energy (squareBox he) (spinOrder _) t 1 φ - energy (squareBox he) (spinOrder _) t 1 ψ) := by
  obtain ⟨K,hK,hk⟩ := assemble a w
  exact form w he hK hA hA' a.accurate.1 a.accurate.2 a.pos a.accuracy (cap_bound a w hK)
    hk a.temporal.1 hg Z V (fun i => family_mono a.coeff le_rfl (hv i)) hp hm hf hn


end Bounds
end Signal
end Record
end Hubbard.Electron
