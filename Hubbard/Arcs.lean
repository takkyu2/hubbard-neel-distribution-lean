module

public import Hubbard.Arc
public import Hubbard.PulseDisk
public import Hubbard.Sampling

@[expose] public section
noncomputable section
open Classical Filter Topology
namespace Hubbard.Sampling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

abbrev Pair (n : ℕ) := Fin (n+1) × Fin (n+1)

def combine (i : Pair n) := coeff n 0 i.1 * coeff n (-Complex.I) i.2

theorem mass :
    ∑ i : Pair n, ‖combine i‖ ≤ Real.exp (6*n)*Real.exp (6*n) := by
  rw [Fintype.sum_prod_type]
  simp only [combine,norm_mul,← Finset.mul_sum,← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => ‖coeff n 0 i‖) (n+1),
      Fin.sum_univ_eq_sum_range (fun i => ‖coeff n (-Complex.I) i‖) (n+1)]
  exact mul_le_mul (coeff_sum (q:=0) (by simp)) (coeff_sum (q:=-Complex.I) (by simp)) (by positivity) (by positivity)

theorem double {v : E} {f : ℕ → E} {g : ℕ → ℕ → E} {A B : ℝ}
    (h : ‖v - ∑ j ∈ Finset.range (n+1), coeff n 0 j • f j‖ ≤ A)
    (hb : 0 ≤ B)
    (ht : ∀ j, j ≤ n → ‖f j - ∑ l ∈ Finset.range (n+1),
        coeff n (-Complex.I) l • g j l‖ ≤ B) :
    ‖v - ∑ i : Pair n, combine i • g i.1 i.2‖ ≤ A + Real.exp (6*n)*B := by
  rw [Fintype.sum_prod_type]
  simp only [combine,mul_smul,← Finset.smul_sum]
  have hs (j : ℕ) := Fin.sum_univ_eq_sum_range (fun l => coeff n (-Complex.I) l • g j l) (n+1)
  simp only [hs]
  rw [Fin.sum_univ_eq_sum_range (fun j => coeff n 0 j • ∑ l ∈ Finset.range (n+1),
    coeff n (-Complex.I) l • g j l) (n+1)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ Finset.range (n+1), coeff n 0 j • f j) _).trans
    (add_le_add h ?_)
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (coeff_sum (n:=n) (q:=0) (by simp)) hb)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_left (ht _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (norm_nonneg _)

end Hubbard.Sampling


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
open Pieces Motion Sampling
variable {L : ℕ} {he : Even (L+3)} {t u e T R D ε η : ℝ}
    {a : Field (Site L)} {w s : ℂ} {n : ℕ}



theorem pulse_late_diff (A : Operator X) (s : ℂ) (a : Field X) :
    Differentiable ℂ (fun z => transport A (s+z) (pulse A z a)) := by
  have he : Differentiable ℂ (exp : Operator X → Operator X) :=
    fun x => (exp_analytic (𝕂:=ℂ) x).differentiableAt
  have ht : Differentiable ℂ (fun z : ℂ => s+z) :=
    (differentiable_const s).add differentiable_id
  have hh := pulse_diff A 0 (b:=fun _ => a) (g:=id) differentiable_id
    (fun _ => differentiable_const _)
  simp only [transport,neg_zero,U_zero,one_mul,mul_one,id_eq] at hh
  exact ((he.comp (ht.smul (differentiable_const A))).mul hh).mul
    (he.comp (ht.neg.smul (differentiable_const A)))



theorem pulse_late (he : Even (L+3)) (e : ℝ)
    (hR : T * speed t u 1 ≤ 1/2) (ht : ‖s‖+2*R ≤ T) :
    Mesh.Disk (fun z => transport (-generator (squareBox he) t u e) (s+z)
      (pulse (-generator (squareBox he) t u e) z a)) R (Real.exp (fee t u T a (imag a))) := by
  refine ⟨pulse_late_diff _ _ _, fun z hz => pulse_bound he e (imag_skew a) ?_ hR⟩
  linarith only [norm_add_le s z,hz,ht]

def budget (t u T η : ℝ) (a : Field X) := (16*(T*speed t u 1)+68*η)*weight a

def loss (n : ℕ) (B r : ℝ) :=
  (1+Real.exp (6*n))*Real.exp B * r^(n+1)

theorem late_sample {τ : ℝ} (he : Even (L+3)) (e : ℝ)
    (hR : T * speed t u 1 ≤ 1/2) (ht : ‖s‖+2*R ≤ T)
    (hn : 0 < n) (hp : 0 ≤ τ) (hr : 2*τ < R)
    (hf : fee t u T a (imag a) ≤ budget t u T η a) :
    let A := -generator (squareBox he) t u e
    ‖transport A s (exp (device a)) -
      ∑ j ∈ Finset.range (n+1), Sampling.coeff n 0 j •
        transport A (s+sample n τ j) (pulse A (sample n τ j) a)‖ ≤
      loss n (budget t u T η a) (4*τ/R) := by
  have hh := approximate (q:=0) (pulse_late (a:=a) he e hR ht) hn (by simp) hp hr
  simp only [zero_mul,add_zero,pulse_zero] at hh
  have hpos : 0 < R := lt_of_le_of_lt (by positivity) hr
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hf) (by positivity)) (by positivity))



theorem turn_sample {z : ℂ} (hev : Even (L+3)) (e : ℝ)
    (h : Slim a (η*ε*D)) (hD : 0 < D) (h1 : D ≤ 1)
    (hε : 0 < ε) (he : 2*ε < 1) (hη : 0 ≤ η) (hη' : η ≤ 1/16)
    (hR : T * speed t u 1 ≤ 1/2) (ht : ‖s‖+‖z‖ ≤ T) (hn : 0 < n) :
    let A := -generator (squareBox hev) t u e
    ‖transport A s (pulse A z a) -
      ∑ j ∈ Finset.range (n+1), Sampling.coeff n (-Complex.I) j •
        transport A s (pulse A z (turn D ε a (sample n ε j)))‖ ≤
      loss n (budget t u T η a) (4*ε) := by
  have hep : ε ≤ 1 := by linarith
  have htp : 0 ≤ T := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans ht
  have hd := pulse_disk (g:=fun _ => z) (b:=turn D ε a) (s:=s) (R:=1)
    (B:=budget t u T η a) hev e (differentiable_const _)
    (fun p => Arc.source_diff D ε (a p)) hR (fun w hw =>
      ⟨ht,_,imag_skew _,h.turn_control hD h1 hε hep hη hη' hw.le htp⟩)
  have hh := approximate (q:=-Complex.I) hd hn (by simp) hε.le he
  simpa only [h.turn_exact hD h1 hε hep hη hη',div_one,loss] using hh



def resolution (n : ℕ) (B τ R ε : ℝ) :=
  loss n B (4*τ/R) + Real.exp (6*n) * loss n B (4*ε)

def moment (A : Operator X) (u : ℝ) (a : Field X) (s : ℂ) (z v ε : ℝ) :=
  transport A (s+z) (pulse A z (turn (z*u/2) ε a v))

variable {τ : ℝ}

structure Scale (t u T R τ ε η : ℝ) (n : ℕ) : Prop where
  hu : 0 < u
  hp : 0 < τ
  ha : 2*τ < R
  hc : τ*u ≤ 1
  he : 0 < ε
  he' : 2*ε < 1
  hη : 0 ≤ η
  hη' : η ≤ 1/16
  hR : T * speed t u 1 ≤ 1/2
  hn : 0 < n

theorem Scale.control (h : Scale t u T R τ ε η n) (ht : 0 ≤ T)
    (ha : Slim a (η*ε*(τ*u/2))) : fee t u T a (imag a) ≤ budget t u T η a := by
  have hb : η*ε*(τ*u/2) ≤ η := by
    have hη := h.hη
    have he := h.he
    exact (mul_le_of_le_one_right (by positivity) (by linarith [h.hc] : τ*u/2 ≤ 1)).trans
      (mul_le_of_le_one_right hη (by linarith [h.he']))
  exact ((ha.mono hb).fee_bound).trans (mul_le_mul_of_nonneg_right
    (by linarith only [h.hη,mul_nonneg ht (speed_nonneg 1 t u)]) (weight_nonneg a))



omit [Fintype X] in
theorem Scale.sample_control (h : Scale t u T R τ ε η n)
    {b : Field X} (hb : Slim b (η*ε*(τ*u/2))) {z : ℝ} (hz : z ∈ Set.Icc τ (2*τ)) :
    0 < z*u/2 ∧ z*u/2 ≤ 1 ∧ Slim b (η*ε*(z*u/2)) := by
  have hu := h.hu
  have hp := h.hp.trans_le hz.1
  have hη := h.hη
  have he := h.he
  refine ⟨by positivity,?_,hb.mono ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hz.2 hu.le,h.hc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz.1 hu.le) (by norm_num)) (by positivity)

theorem Scale.approximation (hev : Even (L+3)) (e : ℝ)
    (h : Scale t u T R τ ε η n) (ht : ‖s‖+2*R ≤ T)
    (ha : Slim a (η*ε*(τ*u/2))) :
    let A := -generator (squareBox hev) t u e
    ‖transport A s (exp (device a)) - ∑ i : Pair n, combine i •
      moment A u a s (sample n τ i.1) (sample n ε i.2) ε‖ ≤
      resolution n (budget t u T η a) τ R ε := by
  have hT : 0 ≤ T := by linarith only [ht,norm_nonneg s,h.hp,h.ha]
  have hh := late_sample hev e h.hR ht h.hn h.hp.le h.ha (h.control hT ha)
  let A := -generator (squareBox hev) t u e
  refine Sampling.double (g:=fun j l => moment A u a s (sample n τ j) (sample n ε l) ε)
    hh ?_ ?_
  · unfold loss
    have he := h.he
    positivity
  intro j hj
  have hz := sample_mem h.hn h.hp.le hj
  obtain ⟨h1,h2,h3⟩ := h.sample_control ha hz
  refine turn_sample hev e h3 h1 h2 h.he h.he' h.hη h.hη' h.hR ?_ h.hn
  refine (add_le_add (norm_add_le ..) le_rfl).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (h.hp.trans_le hz.1)]
  linarith only [ht,h.ha,hz.2]

end Signal
end Record
end Hubbard.Electron
