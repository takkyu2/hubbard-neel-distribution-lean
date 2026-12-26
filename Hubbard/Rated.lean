module

public import Hubbard.SparseExtension

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {ι : Type} {s E T : Finset ι} {i : ι} {d K : ℕ}
  {A B P Q ρ : ℝ} {F H : (ι → ℂ) → ℂ}

/-- At the exceptional vertices we only bound the first power. Everywhere
else all powers have a common geometric bound. -/
def Rated (E : Finset ι) (P Q ρ : ℝ) (F : (ι → ℂ) → ℂ) (A : ℝ) : Prop :=
  ∀ (G D : Type) [AddMonoid G] {χ : G → D → ℂ} {w : G → ℝ}, Law χ w →
    ∀ z : D → ι → ℂ,
      (∀ i ∉ E, ∀ j : ℕ, Wiener χ w (fun t => z t i ^ j) (P * ρ^j)) →
      (∀ i ∈ E, Wiener χ w (fun t => z t i) Q) →
      Wiener χ w (fun t => F (z t)) A

theorem Rated.mono (ha : Rated E P Q ρ F A) (h : A ≤ B) : Rated E P Q ρ F B :=
  fun _ _ _ _ _ l z h₁ h₂ => (ha _ _ l z h₁ h₂).mono h

theorem Rated.const (a : ℂ) : Rated E P Q ρ (fun _ => a) ‖a‖ :=
  fun _ _ _ _ _ l _ _ _ => (l.const a).wiener

theorem Rated.one : Rated E P Q ρ (fun _ => 1) 1 := by
  simpa using (Rated.const (E:=E) (P:=P) (Q:=Q) (ρ:=ρ) 1)

theorem Rated.safe (hi : i ∉ E) (n : ℕ) :
    Rated E P Q ρ (fun z => z i ^ n) (P * ρ^n) :=
  fun _ _ _ _ _ _ _ h _ => h i hi n

theorem Rated.bad (hi : i ∈ E) : Rated E P Q ρ (fun z => z i) Q :=
  fun _ _ _ _ _ _ _ _ h => h i hi

theorem Rated.add (ha : Rated E P Q ρ F A) (hb : Rated E P Q ρ H B) :
    Rated E P Q ρ (fun z => F z + H z) (A+B) :=
  fun _ _ _ _ _ l z h₁ h₂ => (ha _ _ l z h₁ h₂).add (hb _ _ l z h₁ h₂)

theorem Rated.sub (ha : Rated E P Q ρ F A) (hb : Rated E P Q ρ H B) :
    Rated E P Q ρ (fun z => F z - H z) (A+B) :=
  fun _ _ _ _ _ l z h₁ h₂ => (ha _ _ l z h₁ h₂).sub (hb _ _ l z h₁ h₂)

theorem Rated.mul (ha : Rated E P Q ρ F A) (hb : Rated E P Q ρ H B) :
    Rated E P Q ρ (fun z => F z * H z) (A*B) :=
  fun _ _ _ _ _ l z h₁ h₂ => (ha _ _ l z h₁ h₂).mul (hb _ _ l z h₁ h₂) l

theorem Rated.pow (ha : Rated E P Q ρ F A) (n : ℕ) :
    Rated E P Q ρ (fun z => F z ^ n) (A^n) :=
  fun _ _ _ _ _ l z h₁ h₂ => (ha _ _ l z h₁ h₂).pow l n

theorem Rated.sum {J : Type} (s : Finset J) {F : J → (ι → ℂ) → ℂ} {A : J → ℝ}
    (h : ∀ i ∈ s, Rated E P Q ρ (F i) (A i)) :
    Rated E P Q ρ (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, A i) :=
  fun _ _ _ _ _ l z h₁ h₂ => Wiener.sum s (f:=fun i t => F i (z t))
    (fun i hi => h i hi _ _ l z h₁ h₂) l

theorem Rated.prod {J : Type} (s : Finset J) {F : J → (ι → ℂ) → ℂ} {A : J → ℝ}
    (h : ∀ i ∈ s, Rated E P Q ρ (F i) (A i)) :
    Rated E P Q ρ (fun z => ∏ i ∈ s, F i z) (∏ i ∈ s, A i) :=
  fun _ _ _ _ _ l z h₁ h₂ => Wiener.prod s (f:=fun i t => F i (z t))
    (fun i hi => h i hi _ _ l z h₁ h₂) l

theorem Rated.point (h : Rated E P Q ρ F A) (hP : 1 ≤ P) {z : ι → ℂ}
    (hz : ∀ i ∉ E, ‖z i‖ ≤ ρ) (h' : ∀ i ∈ E, ‖z i‖ ≤ Q) : ‖F z‖ ≤ A := by
  have l : Law (fun (_ : ℤ) (_ : Unit) => (1:ℂ)) (fun _ => 1) :=
    ⟨fun _ => rfl,by simp,by simp,rfl,by simp,by simp⟩
  refine (h ℤ Unit l (fun _ => z) ?_ ?_).bound l ()
  · intro i hi n
    apply (l.const (z i ^ n)).wiener.mono
    rw [norm_pow]
    have hu := hz i hi
    exact (pow_le_pow_left₀ (norm_nonneg _) hu n).trans
      (le_mul_of_one_le_left (pow_nonneg ((norm_nonneg _).trans hu) n) hP)
  intro i hi
  exact (l.const (z i)).wiener.mono (h' i hi)

theorem Rated.near_prod {J : Type} (s : Finset J) {F : J → (ι → ℂ) → ℂ} {A : J → ℝ}
    (h : ∀ i ∈ s, Rated E P Q ρ (F i) (A i)) :
    Rated E P Q ρ (fun z => 1 - ∏ i ∈ s, (1 - F i z)) ((∏ i ∈ s, (1 + A i))-1) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sub_self]
    simpa only [norm_zero] using (Rated.const (E:=E) (P:=P) (Q:=Q) (ρ:=ρ) 0)
  | @insert i s hi ih =>
    have hs := fun j (hj : j ∈ s) => h j (mem_insert_of_mem hj)
    have hx := (h i (mem_insert_self _ _)).mul
      (Rated.prod s (F:=fun j z => 1 - F j z) (A:=fun j => 1 + A j)
        (fun j hj => Rated.one.sub (hs j hj)))
    simp only [prod_insert hi]
    convert (ih hs).add hx using 1
    · funext z
      ring
    ring

end Hubbard.Trig
