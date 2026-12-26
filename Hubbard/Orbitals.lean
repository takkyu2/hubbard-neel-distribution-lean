module

public import Hubbard.Composite
public import Hubbard.Factors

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
open Pieces Script Motion
variable {r : ℝ} {i : X} {a : Field X}
def shift (r : ℝ) (s : Bool) := if s then Complex.I * (r:ℂ) else -(Complex.I * (r:ℂ))
def logMark (r : ℝ) (s : Bool) := Complex.log (1+shift r s)
def tag (i : X) (r : ℝ) : Field X := fun p => if p.1 = i then logMark r p.2 else 0

theorem shift_norm (r : ℝ) (s : Bool) : ‖shift r s‖ = |r| := by
  cases s <;> simp [shift]

theorem shift_re (r : ℝ) (s : Bool) : (shift r s).re = 0 := by
  cases s <;> simp [shift]

theorem logMark_exp (r : ℝ) (s : Bool) : Complex.exp (logMark r s) = 1+shift r s := by
  apply Complex.exp_log
  intro h
  simpa [shift_re] using congrArg Complex.re h

theorem occup_diagonal (o : Ordering X) (i : X) (s : Bool) :
    n o i s = Matrix.diagonal (fun σ => if σ (i,s) then (1:ℂ) else 0) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [n_eq,number_action,Matrix.mulVec_diagonal]
  cases σ (i,s) <;> simp

def flag (i : X) (s : Bool) (σ : Config (Mode X)) : ℂ :=
  if σ (i,true) = s ∧ σ (i,false) = s then 1 else 0

theorem pin_diagonal (i : X) (s : Bool) :
    cp (pin i s) = Matrix.diagonal (flag i s) := by
  cases s
  · rw [cp_pin_down,occup_diagonal,occup_diagonal,← Matrix.diagonal_one,
      Matrix.diagonal_sub,Matrix.diagonal_sub,Matrix.diagonal_mul_diagonal]
    congr 1
    funext σ
    cases h : σ (i,true) <;> cases k : σ (i,false) <;> simp [flag,h,k]
  rw [cp_pin_up,occup_diagonal,occup_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext σ
  cases h : σ (i,true) <;> cases k : σ (i,false) <;> simp [flag,h,k]



def value (a : Field X) (σ : Config (Mode X)) : ℂ :=
  ∑ p, a p * flag p.1 p.2 σ

theorem device_value (a : Field X) : device a = Matrix.diagonal (value a) := by
  ext σ ρ : 1
  by_cases h : σ = ρ
  · subst ρ
    simp [device,Matrix.sum_apply,pin_diagonal,value]
  simp [device,Matrix.sum_apply,pin_diagonal,h]

theorem exp_device (a : Field X) :
    exp (device a) = Matrix.diagonal fun σ => Complex.exp (value a σ) := by
  rw [device_value,Matrix.exp_diagonal]
  congr 1
  funext σ
  rw [Complex.exp_eq_exp_ℂ]
  exact map_exp (Pi.evalRingHom _ σ) (continuous_apply σ) _

theorem exp_device_add (a b : Field X) :
    exp (device (a+b)) = exp (device a) * exp (device b) := by
  rw [exp_device,exp_device,exp_device,Matrix.diagonal_mul_diagonal]
  simp [value,add_mul,Finset.sum_add_distrib,Complex.exp_add]

theorem value_tag (i : X) (r : ℝ) (σ : Config (Mode X)) :
    value (tag i r) σ =
      logMark r true * flag i true σ + logMark r false * flag i false σ := by
  simp [value,tag,Fintype.sum_prod_type,ite_mul]

theorem exp_tag (i : X) (r : ℝ) :
    exp (device (tag i r)) =
      1 + (Complex.I*r) • (cp (pin i true) - cp (pin i false)) := by
  rw [exp_device,pin_diagonal,pin_diagonal,Matrix.diagonal_sub,← Matrix.diagonal_smul,
    ← Matrix.diagonal_one,Matrix.diagonal_add]
  congr 1
  funext σ
  rw [value_tag]
  cases h : σ (i,true) <;> cases k : σ (i,false) <;>
    simp [flag,h,k,logMark_exp] <;> simp [shift]



variable {b : ℝ} {Y : Finset X}

theorem mark_size (hr : |r| ≤ 1/2) (s : Bool) : ‖logMark r s‖ ≤ 2*|r| := by
  have h := Complex.norm_log_one_add_half_le_self (show ‖shift r s‖ ≤ 1/2 by rwa [shift_norm])
  unfold logMark
  rw [shift_norm] at h
  linarith [abs_nonneg r]

theorem mark_real (hr : |r| ≤ 1/2) (s : Bool) :
    |(logMark r s).re| ≤ 2*|r| * ‖logMark r s‖ := by
  have h := Arc.log_error (show ‖shift r s‖ ≤ 1/2 by rwa [shift_norm])
  change ‖logMark r s - shift r s‖ ≤ _ at h
  have h1 := (Complex.abs_re_le_norm _).trans h
  have h2 := norm_le_norm_sub_add (shift r s) (logMark r s)
  rw [norm_sub_rev] at h2
  rw [Complex.sub_re,shift_re,sub_zero,shift_norm] at h1
  rw [shift_norm] at h h2
  have h3 : |r| ≤ 2*‖logMark r s‖ := by nlinarith [abs_nonneg r]
  nlinarith only [h1,mul_le_mul_of_nonneg_left h3 (abs_nonneg r)]

omit [Fintype X] in
theorem tag_small (i : X) (hr : |r| ≤ 1/2) (hb : 2*|r| ≤ b) :
    Slim (tag i r) b := by
  have h0 : 0 ≤ b := (by positivity : 0 ≤ 2*|r|).trans hb
  constructor <;> intro p <;> simp only [tag] <;> split
  · exact (mark_size hr _).trans hb
  · simpa using h0
  · exact (mark_real hr _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  simp

theorem tag_weight (i : X) (hr : |r| ≤ 1/2) : weight (tag i r) ≤ 4*|r| := by
  have hh : weight (tag i r) = ‖logMark r true‖+‖logMark r false‖ := by
    simp [weight,tag,Fintype.sum_prod_type,apply_ite norm]
  rw [hh]
  linarith only [mark_size hr true,mark_size hr false]

omit [Fintype X] in
theorem tag_local (hi : i ∈ Y) : Local Y (tag i r) := by
  intro p hp
  rw [tag,ite_eq_right (fun h : p.1 = i => hp (h.symm ▸ hi))]

theorem weight_add (a b : Field X) : weight (a+b) ≤ weight a + weight b := by
  rw [weight,weight,weight,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => norm_add_le (a p) (b p)

omit [Fintype X] in
theorem Slim.tag (h : Slim a b) (h0 : ∀ s, a (i,s) = 0)
    (hr : |r| ≤ 1/2) (hb : 2*|r| ≤ b) : Slim (Signal.tag i r + a) b := by
  have hx (p : X × Bool) :
      (Signal.tag i r + a) p = Signal.tag i r p ∨ (Signal.tag i r + a) p = a p := by
    rcases p with ⟨j,s⟩
    by_cases hj : j = i
    · subst j; left; simp [h0]
    right; simp [Signal.tag,hj]
  have hh := tag_small i hr hb
  constructor <;> intro p <;> rcases hx p with hp|hp <;> rw [hp]
  · exact hh.size p
  · exact h.size p
  · exact hh.real p
  exact h.real p



open Cube.Polynomial
def gamma (a : ℝ) (s : Bool) : ℂ :=
  if s then (((1+a)/2:ℝ):ℂ) else (((a-1)/2:ℝ):ℂ)
def delta (c : ℝ) (s : Bool) := if s then c/2 else -(c/2)

theorem mass_gamma {a : ℝ} (ha : |a| ≤ 1) :
    ∑ s, ‖gamma a s‖ = 1 := by
  obtain ⟨h1,h2⟩ := abs_le.mp ha
  simp only [Fintype.sum_bool,gamma,ite_true,Bool.false_eq_true,ite_false,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ (1+a)/2),
    abs_of_nonpos (by linarith : (a-1)/2 ≤ 0)]
  ring

theorem delta_abs (c : ℝ) (s : Bool) : |delta c s| = |c|/2 := by
  cases s <;> simp [delta,abs_div]

theorem expand_tag (G : Lattice X) (i : X) (a c : ℝ) :
    act (shiba G (spinOrder X))ᴴ (ordinary (spinOrder X) i a c) =
      ∑ s, gamma a s • exp (device (tag i (delta c s))) := by
  have h := shiba_gate G (spinOrder X)
  have he : ordinary (spinOrder X) i a c =
      act (shiba G (spinOrder X)) (∑ s, gamma a s • exp (device (tag i (delta c s)))) := by
    rw [Fintype.sum_bool]
    simp only [ordinary,exp_tag,act_add,act_smul,act_sub,h.one,pin_single,sign_single,gamma,delta,
      Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_div,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_neg]
    module
  rw [he,Current.move_back h]



def amplitude (l : List (Phase X)) := (l.map fun j => |j.c|).sum

def SlimList (l : List (Phase X)) (b : ℝ) :=
  (l.map Phase.site).Nodup ∧ ∀ j ∈ l, |j.a| ≤ 1 ∧ |j.c| ≤ b

def coefficients (G : Lattice X) (l : List (Phase X)) (b : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℂ) (a : I → Field X),
    (∑ i, ‖c i‖) = 1 ∧
    (∀ i, Local (l.map Phase.site).toFinset (a i) ∧ Slim (a i) b ∧ weight (a i) ≤ 2*amplitude l) ∧
    act (shiba G (spinOrder X))ᴴ (l.map (Phase.op (spinOrder X))).prod =
      ∑ i, c i • exp (device (a i))

omit [Fintype X] in
theorem SlimList.next {l : List (Phase X)} {j : Phase X} (h : SlimList (j::l) b) :
    j.site ∉ (l.map Phase.site).toFinset ∧ |j.a| ≤ 1 ∧ |j.c| ≤ b ∧ SlimList l b := by
  have hd := List.nodup_cons.mp (show (j.site::l.map Phase.site).Nodup from h.1)
  have hg := h.2 j (List.mem_cons_self ..)
  exact ⟨by simpa using hd.1,hg.1,hg.2,hd.2,fun i hi => h.2 _ (List.mem_cons_of_mem _ hi)⟩

theorem expand_list (G : Lattice X) {l : List (Phase X)} (hl : SlimList l b)
    (hb : 0 ≤ b) (hb' : b ≤ 1) : coefficients G l b := by
  induction l with
  | nil =>
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ => 0,by simp,?_,?_⟩
    · exact fun _ => ⟨fun _ _ => rfl,⟨fun _ => by simpa using hb,fun _ => by simp⟩,
        by simp [amplitude,weight]⟩
    simp [device,(shiba_gate G (spinOrder X)).adj.one]
  | cons j l ih =>
    obtain ⟨hj,hja,hjc,hl⟩ := hl.next
    obtain ⟨I,f,c,a,hc,ha,he⟩ := ih hl
    refine ⟨Bool × I,inferInstance,fun x => gamma j.a x.1 * c x.2,
      fun x => tag j.site (delta j.c x.1) + a x.2,?_,?_,?_⟩
    · simp only [Fintype.sum_prod_type,norm_mul,← Finset.mul_sum,hc,mul_one,mass_gamma hja]
    · rintro ⟨s,i⟩
      have hr : |delta j.c s| ≤ 1/2 := by rw [delta_abs]; linarith
      refine ⟨?_,(ha i).2.1.tag (fun q => (ha i).1 _ hj) hr (by rw [delta_abs]; linarith),
        (weight_add ..).trans ?_⟩
      · rintro ⟨z,q⟩ hz
        simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,not_or] at hz
        simp [tag,hz.1,(ha i).1 (z,q) hz.2]
      simp only [amplitude,List.map_cons,List.sum_cons]
      have hw := (ha i).2.2
      unfold amplitude at hw
      have ht := tag_weight j.site hr
      rw [delta_abs] at ht
      linarith only [ht,hw]
    rw [List.map_cons,List.prod_cons,(shiba_gate G _).adj.act_mul,he,Phase.op,expand_tag,Finset.sum_mul]
    simp only [Fintype.sum_prod_type,Finset.mul_sum,
      smul_mul_assoc,mul_smul_comm,mul_smul,exp_device_add]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _


end Signal
end Record
end Hubbard.Electron
