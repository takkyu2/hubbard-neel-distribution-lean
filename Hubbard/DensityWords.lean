module

public import Hubbard.Current

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Current
abbrev Slot (X : Type) := X × Bool
def speed (w : List (Slot X)) : ℕ := (w.map fun a => if a.2 then 1 else 0).sum
def value (B : Slot X → Operator X) (w : List (Slot X)) := (w.map B).prod

/-- A real linear combination of words of a prescribed length and number of
time derivatives. The last parameter bounds the coefficient variation. -/
def Cost (B : Slot X → Operator X) (Ω : Set X) (P : Operator X) (n k : ℕ) (b : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → List (Slot X)) (a : I → ℝ),
    (∀ i, (w i).length = n ∧ speed (w i) = k ∧ ∀ p ∈ w i, p.1 ∈ Ω) ∧
    ∑ i, |a i| ≤ b ∧ (∑ i, (a i:ℂ) • value B (w i)) = P

namespace Cost
variable {B : Slot X → Operator X} {Ω : Set X}
variable {P Q : Operator X} {n k m j : ℕ} {b c : ℝ}

theorem pulse (B : Slot X → Operator X) {i : X} (h : i ∈ Ω) (s : Bool) :
    Cost B Ω (B (i,s)) 1 (if s then 1 else 0) 1 := by
  refine ⟨Unit,inferInstance,fun _ => [(i,s)],fun _ => 1,?_⟩
  simp [speed,value,h]

theorem bound (h : Cost B Ω P n k b) (hbc : b ≤ c) : Cost B Ω P n k c := by
  obtain ⟨I,F,w,a,hw,ha,hp⟩ := h
  exact ⟨I,F,w,a,hw,ha.trans hbc,hp⟩

theorem nonneg (h : Cost B Ω P n k b) : 0 ≤ b := by
  obtain ⟨I,F,w,a,_,ha,_⟩ := h
  exact le_trans (by positivity) ha

theorem scale (h : Cost B Ω P n k b) (x : ℝ) :
    Cost B Ω ((x:ℂ) • P) n k (|x| * b) := by
  obtain ⟨I,F,w,a,hw,ha,rfl⟩ := h
  refine ⟨I,F,w,fun i => x*a i,hw,?_,?_⟩
  · simp only [abs_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  simp only [Finset.smul_sum,Complex.ofReal_mul,smul_smul]

theorem sub (h : Cost B Ω P n k b) (g : Cost B Ω Q n k c) :
    Cost B Ω (P-Q) n k (b+c) := by
  obtain ⟨I,F,w,a,hw,ha,rfl⟩ := h
  obtain ⟨J,D,v,d,hv,hd,rfl⟩ := g
  refine ⟨I ⊕ J,inferInstance,Sum.elim w v,Sum.elim a (fun i => -d i),?_,?_,?_⟩
  · exact fun i => Sum.rec hw hv i
  · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,abs_neg] using add_le_add ha hd
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_neg,neg_smul,
    Finset.sum_neg_distrib,sub_eq_add_neg]

theorem mul (h : Cost B Ω P n k b) (g : Cost B Ω Q m j c) :
    Cost B Ω (P*Q) (n+m) (k+j) (b*c) := by
  have hb := h.nonneg
  obtain ⟨I,F,w,a,hw,ha,rfl⟩ := h
  obtain ⟨J,D,v,d,hv,hd,rfl⟩ := g
  refine ⟨I × J,inferInstance,fun i => w i.1 ++ v i.2,fun i => a i.1 * d i.2,?_,?_,?_⟩
  · rintro ⟨i,l⟩
    refine ⟨by simp [(hw i).1,(hv l).1],?_,?_⟩
    · simp only [speed,List.map_append,List.sum_append]
      exact congrArg₂ (· + ·) (hw i).2.1 (hv l).2.1
    intro p hp
    rcases List.mem_append.mp hp with ha|hb
    · exact (hw i).2.2 p ha
    exact (hv l).2.2 p hb
  · simp only [Fintype.sum_prod_type,abs_mul,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul ha hd (by positivity) hb
  rw [Finset.sum_mul]
  simp only [Fintype.sum_prod_type,value,List.map_append,List.prod_append,Complex.ofReal_mul,
    Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm (a i:ℂ)]

theorem comm (h : Cost B Ω P n k b) (g : Cost B Ω Q m j c) :
    Cost B Ω (bracket P Q) (n+m) (k+j) (2*b*c) := by
  have he := g.mul h
  rw [Nat.add_comm m,Nat.add_comm j,mul_comm c] at he
  exact ((h.mul g).sub he).bound (by linarith)

end Cost

variable (G : Lattice X) (o : Ordering X) (t u e : ℝ)
variable {Ω : Set X}

def alphabet (p : Slot X) : Operator X :=
  if p.2 then bracket (shifted G o t u e) (Z o p.1) else Z o p.1

theorem mark {i : X} (hi : i ∈ Ω) :
    Cost (alphabet G o t u e) Ω (Z o i) 1 0 1 :=
  Cost.pulse _ hi false

theorem rate {i : X} (hi : i ∈ Ω) :
    Cost (alphabet G o t u e) Ω (bracket (shifted G o t u e) (Z o i)) 1 1 1 :=
  Cost.pulse _ hi true

theorem unit_hit {i j : X} (h : 0 < multiplicity G i j) : 1 ≤ multiplicity G i j := by
  let H := Finset.univ.filter fun p : X × Bool =>
    (i = p.1 ∧ j = G.next p.1 p.2) ∨ (i = G.next p.1 p.2 ∧ j = p.1)
  have he : multiplicity G i j = (H.card:ℝ) := by
    rw [show (H.card:ℝ) = ∑ _ ∈ H, (1:ℝ) by simp]
    simp only [H,Finset.sum_filter,Fintype.sum_prod_type,multiplicity,hits]
  rw [he] at h ⊢
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (show 0 < H.card by exact_mod_cast h))

theorem edge (ht : 0 < t) {i j : X} (hi : i ∈ Ω) (hj : j ∈ Ω)
    (hne : i ≠ j) (h : 0 < multiplicity G i j) :
    Cost (alphabet G o t u e) Ω (route o i j 1) 2 1 (2/t) := by
  have ha := ((mark G o t u e hi).comm (rate G o t u e hj)).scale
    ((-t * multiplicity G i j)⁻¹)
  rw [detect _ _ _ _ _ hne,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_neg,smul_smul,
    inv_mul_cancel₀ (by simp [ht.ne',h.ne']),one_smul] at ha
  refine ha.bound ?_
  rw [abs_inv,abs_mul,abs_neg,abs_of_pos ht,abs_of_pos h]
  have hh := unit_hit G h
  field_simp
  linarith

/-- Walk with no return to the initial vertex. Repeated interior
vertices are permitted. -/
inductive Walk (Ω : Set X) (i : X) : X → ℕ → Prop
  | adjacent {j : X} (hi : i ∈ Ω) (hj : j ∈ Ω) (h : i ≠ j)
      (hp : 0 < multiplicity G i j) : Walk Ω i j 1
  | step {j l : X} {d : ℕ} (prev : Walk Ω i j d) (hl : l ∈ Ω)
      (h : j ≠ l) (g : i ≠ l) (hp : 0 < multiplicity G j l) : Walk Ω i l (d+1)

theorem ends {i j : X} {d : ℕ} (h : Walk G Ω i j d) :
    i ∈ Ω ∧ j ∈ Ω ∧ i ≠ j := by
  induction h with
  | adjacent hi hj h _ => exact ⟨hi,hj,h⟩
  | step _ hl _ g _ ih => exact ⟨ih.1,hl,g⟩

theorem path (ht : 0 < t) {i j : X} {d : ℕ} (h : Walk G Ω i j d) :
    ∃ z : ℝ, |z| = 1 ∧
      Cost (alphabet G o t u e) Ω (route o i j z) (2*d) d ((4/t)^d) := by
  induction h with
  | adjacent hi hj h hp =>
    refine ⟨1,abs_one,?_⟩
    rw [Complex.ofReal_one,pow_one]
    exact (edge G o t u e ht hi hj h hp).bound (by gcongr; norm_num)
  | @step j l d prev hl h g hp ih =>
    obtain ⟨z,hz,hh⟩ := ih
    refine ⟨-z,by rw [abs_neg,hz],?_⟩
    obtain ⟨_,hj,hi⟩ := ends G prev
    have he := hh.comm (edge G o t u e ht hj hl h hp)
    rw [extend _ hi h g,mul_one,← Complex.ofReal_neg] at he
    rw [Nat.mul_succ]
    exact he.bound (by rw [pow_succ]; exact le_of_eq (by ring))

/-- The endpoint current uses only density pulses and first derivatives.
No single-occupancy projection or assumption on the tested vector is needed. -/
theorem generate (ht : 0 < t) {i j : X} {d : ℕ} (h : Walk G Ω i j d) :
    Cost (alphabet G o t u e) Ω (twist o i j) (4*d+1) (2*d) ((4/t)^(2*d)) := by
  obtain ⟨z,hz,hh⟩ := path G o t u e ht h
  obtain ⟨hi,_,hij⟩ := ends G h
  have he := ((mark G o t u e hi).comm (hh.mul hh)).scale ((-4*z)⁻¹)
  have hn : z ≠ 0 := abs_ne_zero.mp (hz ▸ one_ne_zero)
  rw [← sq,extract o hij,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_ofNat,smul_smul,inv_mul_cancel₀ (by simp [hn]),one_smul] at he
  rw [show 1+(2*d+2*d) = 4*d+1 by omega,show 0+(d+d) = 2*d by omega] at he
  refine he.bound ?_
  rw [abs_inv,abs_mul,abs_neg,hz,two_mul d,pow_add]
  norm_num
  nlinarith [sq_nonneg ((4/t)^d)]

theorem any_walk (hc : G.Connected) {i j : X} (h : i ≠ j) :
    ∃ d, Walk G Set.univ i j d := by
  let P (v : X) := i = v ∨ ∃ d, Walk G Set.univ i v d
  have he : ∀ v a, P v → P (G.next v a) := by
    intro v a hv
    by_cases he : i = G.next v a
    · exact Or.inl he
    right
    rcases hv with rfl | ⟨d,hv⟩
    · exact ⟨1,.adjacent (Set.mem_univ _) (Set.mem_univ _) he (multiplicity_pos G _ a)⟩
    exact ⟨d+1,.step hv (Set.mem_univ _) (G.next_ne _ a).symm he (multiplicity_pos G _ a)⟩
  exact (hc P he i (Or.inl rfl) j).resolve_left h

end Current
end Hubbard.Electron
