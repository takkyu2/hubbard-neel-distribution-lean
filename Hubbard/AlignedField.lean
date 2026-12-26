module

public import Hubbard.RealGauge

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open Electron Electron.Record Electron.Record.Branch
open scoped ComplexOrder Matrix.Norms.L2Operator
local notation "ω" => spinOrder M
local notation "τ" => order M
variable {Λ : Electron.Lattice M} {r u : ℝ} {F G : Operator M}

def gaugeUp (s : M → ℝ) : Mode M → ℝ := fun p => if p.2 then s p.1 else 0

theorem tilt_bilinear (s : Mode M → ℝ) (i j : M) (b d : Bool) :
    tilt s (bilinear ω i b j d) =
      (Real.exp (s (i,b) - s (j,d)):ℂ) • bilinear ω i b j d := by
  rw [bilinear,create,destroy,tilt_mul,tilt_up,tilt_down,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,← Real.exp_add,sub_eq_add_neg]

theorem tilt_n (s : Mode M → ℝ) (i : M) (b : Bool) : tilt s (n ω i b) = n ω i b := by
  rw [n,tilt_bilinear,sub_self,Real.exp_zero,Complex.ofReal_one,one_smul]

theorem tilt_long (s : Mode M → ℝ) (v : M → ℝ) : tilt s (longitudinal v) = longitudinal v := by
  simp only [longitudinal,sz,tilt_sum,tilt_smul,tilt_add,tilt_one,tilt_sub,tilt_n]

theorem tilt_plus (s : M → ℝ) (i : M) :
    tilt (gaugeUp s) (plus ω i) = (Real.exp (s i):ℂ) • plus ω i := by
  rw [plus,tilt_bilinear]
  simp [gaugeUp]

theorem tilt_minus (s : M → ℝ) (i : M) :
    tilt (gaugeUp s) (minus ω i) = (Real.exp (-s i):ℂ) • minus ω i := by
  rw [minus,tilt_bilinear]
  simp [gaugeUp]

theorem exp_cancel (a b : ℝ) :
    ((((Real.exp (-a)*b:ℝ) : ℂ) * (Real.exp a:ℂ)):ℂ) = (b:ℂ) := by
  rw [← Complex.ofReal_mul,mul_right_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem tilt_transverse (Λ : Electron.Lattice M) {s f : M → ℝ} {a : ℝ}
    (hs : ∀ i, f i ≠ 0 → s i = a) :
    tilt (gaugeUp s) (transverse Λ f (Real.exp (-a)) (Real.exp a)) = transverse Λ f 1 1 := by
  rw [transverse,transverse,tilt_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : f i = 0
  · simp [hi,tilt]
  have hx : ((Real.exp a * f i:ℝ):ℂ) * (Real.exp (-a):ℂ) = f i := by
    simpa only [neg_neg] using exp_cancel (-a) (f i)
  rw [tilt_add,tilt_smul,tilt_smul,tilt_plus,tilt_smul,tilt_smul,tilt_minus,
    hs i hi,smul_comm (Λ.sign i:ℂ) (Real.exp a:ℂ),smul_smul,exp_cancel,
    smul_comm (Λ.sign i:ℂ) (Real.exp (-a):ℂ),smul_smul _ (Real.exp (-a):ℂ),hx,one_mul]

theorem move_low (s : Mode M → ℝ) {p : ℝ} (h : LoRate (tilt s F) p) :
    LoRate F p := by
  apply h.transfer (R := gauge (-s)) (S := gauge s) _ (gauge_cancel s)
  rw [tilt,← mul_assoc,← mul_assoc,gauge_rev,one_mul]

theorem move_high (s : Mode M → ℝ) {p : ℝ} (h : HiRate (tilt s F) p) :
    HiRate F p := by
  apply h.transfer (R := gauge s) (S := gauge (-s)) _ (gauge_rev s)
  rw [tilt,mul_assoc _ (gauge (-s)),gauge_rev,mul_one]

theorem tilt_const (Λ : Electron.Lattice M) (r u a : ℝ) :
    tilt (gaugeUp fun _ => a) (centered Λ ω r u) = centered Λ ω r u := by
  simp only [centered,H,tilt_sub,tilt_add,tilt_smul,tilt_one,
    N,doublons,hopping,tilt_sum,tilt_mul,tilt_n,link,tilt_bilinear,
    gaugeUp,sub_self,Real.exp_zero,Complex.ofReal_one,one_smul]

theorem aligned (Λ : Electron.Lattice M) (r u : ℝ) (v f g : M → ℝ) (a : ℝ) :
    LoRate (physical Λ r u v f g (Real.exp (-a)) (Real.exp a) (Real.exp (-a)) (Real.exp a))
      (level Λ r u v f g 1 1) := by
  apply move_low (gaugeUp fun _ => a)
  rw [physical,tilt_add,tilt_add,tilt_add,tilt_neg,tilt_const,tilt_long,
    tilt_transverse Λ (f := f) (a := a) (fun _ _ => rfl),
    tilt_transverse Λ (f := g) (a := a) (fun _ _ => rfl)]
  exact (peak_pressure (physical_hermitian ..)).rates.1

end Transverse
end Hubbard
