module

public import Hubbard.Matching

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open Reflection

variable {G : Lattice X} {o : Ordering X} {t u e : ℝ} {ψ φ : Ket X}

theorem shiba_etaMinus (G : Lattice X) (o : Ordering X) :
    act (shiba G o) (etaMinus G o) = TotalMinus o := by
  have he (i : X) : (G.sign i:ℂ) * G.sign i = 1 := by exact_mod_cast G.unit i
  simp only [etaMinus,act_sum,act_smul,shiba_pair,smul_smul,he,one_smul,TotalMinus]

theorem shiba_lower (G : Lattice X) (o : Ordering X) (ψ : Ket X) :
    shiba G o *ᵥ (TotalMinus o *ᵥ ψ) = etaMinus G o *ᵥ (shiba G o *ᵥ ψ) := by
  rw [← shiba_etaMinus G,act,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Gate.undo (shiba_gate G o)]

theorem At.shiba (h : At G o t u e ψ) (hb : Balanced o ψ) :
    At G o t (-u) (e - u * (Fintype.card X / 2 : ℝ)) (Electron.shiba G o *ᵥ ψ) := by
  refine ⟨((balanced_iff _ _).mp ((shiba_balanced_iff G _ _).mpr hb)).1,?_⟩
  rw [Gate.eigen (shiba_gate G o),shiba_H,Matrix.sub_mulVec,Matrix.smul_mulVec,h.2,hb true,
    smul_smul,← sub_smul]
  simp only [size,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_ofNat]

theorem Balanced.weight (h : Balanced o ψ) : Weight o 0 ψ := by
  simpa [Weight] using h true

theorem Balanced.restored (h : Balanced o ψ) (hh : Half o (TotalMinus o *ᵥ TotalPlus o *ᵥ ψ)) :
    Balanced o (TotalMinus o *ᵥ TotalPlus o *ᵥ ψ) :=
  (show Weight o 0 _ from h.weight.raise.lower).balanced hh

theorem Balanced.singlet (h : Balanced o ψ) (hz : TotalMinus o *ᵥ TotalPlus o *ᵥ ψ = 0) :
    Singlet o ψ := by
  have hu : TotalPlus o *ᵥ ψ = 0 := by
    by_contra hn
    exact range_not_kernel hn (by rwa [adj_TotalPlus])
  have h0 := h.weight.norm_diff ((balanced_iff _ _).mp h).1
  exact ⟨hu,mass_zero (by simpa only [hu,mass_zero_wave,Int.cast_zero,mul_zero,zero_mul,sub_zero]
    using h0)⟩

theorem Ground.detect (h : Ground G (spinOrder X) t (-u) ψ)
    (he : Even (Fintype.card X)) (hc : G.Connected) (ht : 0 < t) (hu : 0 < u) (m : Matching G)
    (hf : At G (spinOrder X) t (-u) (energy G (spinOrder X) t (-u) ψ) φ)
    (hb : Balanced (spinOrder X) φ) (hz : test m.weight (coeff φ) = 0) : φ = 0 := by
  apply coeff_injective
  rw [coeff_zero]
  exact (h.reflection he hu).zero_of_test (irreducible hc ht) ((balanced_coeff he _ _).mp hb)
    hf.coefficient m.nonneg m.positive hz

open Reflection

variable {G : Lattice X} {o : Ordering X} {t u e : ℝ} {ψ φ : Ket X}

theorem Ground.attractive_singlet (h : Ground G (spinOrder X) t (-u) ψ)
    (he : Even (Fintype.card X)) (hc : G.Connected) (ht : 0 < t) (hu : 0 < u) (m : Matching G) :
    Singlet (spinOrder X) ψ := by
  apply h.singlet_of_balanced he
  intro ξ hx
  have hg := hx.ground he
  have hf := hg.at_energy.plus.minus
  exact hx.2.1.singlet (hg.detect he hc ht hu m hf (hx.2.1.restored hf.1) (test_minus _ _))

theorem Ground.repulsive_singlet (h : Ground G (spinOrder X) t u ψ)
    (he : Even (Fintype.card X)) (hc : G.Connected) (ht : 0 < t) (hu : 0 < u) (m : Matching G) :
    Singlet (spinOrder X) ψ := by
  apply h.singlet_of_balanced he
  intro ξ hx
  have hg := ((shiba_balanced_ground_iff G _ _ t u).mpr hx).ground he
  have hf := (hx.ground he).at_energy.plus.minus
  have hb := hx.2.1.restored hf.1
  have hs := hf.shiba hb
  rw [← shiba_energy G _ ξ t u hx.1 hx.2.1] at hs
  have hz := hg.detect he hc ht hu m hs ((shiba_balanced_iff G _ _).mpr hb)
    (by rw [shiba_lower]; exact m.test_eta _)
  apply hx.2.1.singlet
  exact Gate.injective (shiba_gate G _) (hz.trans (Matrix.mulVec_zero _).symm)

theorem Ground.ne (h : Ground G o t u ψ) : ψ ≠ 0 := by
  rintro rfl
  exact zero_ne_one (mass_zero_wave.symm.trans h.1)

theorem Ground.eq_energy (h : Ground G o t u ψ) (h' : Ground G o t u φ) :
    energy G o t u ψ = energy G o t u φ :=
  le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

theorem Ground.attractive_unique (h : Ground G (spinOrder X) t (-u) ψ)
    (he : Even (Fintype.card X)) (hc : G.Connected) (ht : 0 < t) (hu : 0 < u) (m : Matching G)
    (h' : Ground G (spinOrder X) t (-u) φ) : ∃ z : ℂ, φ = z • ψ := by
  have hb := (h.attractive_singlet he hc ht hu m).balanced h.2.1
  have hc' := (h'.attractive_singlet he hc ht hu m).balanced h'.2.1
  have he' := h'.at_energy.coefficient
  rw [h'.eq_energy h] at he'
  have hn : coeff ψ ≠ 0 := fun hz => h.ne (coeff_injective (hz.trans coeff_zero.symm))
  obtain ⟨z,hz⟩ := (h.reflection he hu).unique (irreducible hc ht)
    ((balanced_coeff he _ _).mp hb) ((balanced_coeff he _ _).mp hc')
    h.at_energy.coefficient he' hn
  exact ⟨z,coeff_injective hz⟩

theorem Ground.repulsive_unique (h : Ground G (spinOrder X) t u ψ)
    (he : Even (Fintype.card X)) (hc : G.Connected) (ht : 0 < t) (hu : 0 < u) (m : Matching G)
    (h' : Ground G (spinOrder X) t u φ) : ∃ z : ℂ, φ = z • ψ := by
  have h1 := (h.shiba_ground he (h.repulsive_singlet he hc ht hu m)).1
  have h2 := (h'.shiba_ground he (h'.repulsive_singlet he hc ht hu m)).1
  obtain ⟨z,hz⟩ := h1.attractive_unique he hc ht hu m h2
  exact ⟨z,Gate.injective (shiba_gate G _) (hz.trans (Matrix.mulVec_smul _ _ _).symm)⟩

theorem Ground.agree (h : Ground G o t u ψ) (h' : Ground G o t u φ)
    (hp : ∃ z : ℂ, φ = z • ψ) (A : Operator X) : ev φ A = ev ψ A := by
  obtain ⟨z,rfl⟩ := hp
  have hh := h'.1
  rw [mass_smul,h.1,mul_one] at hh
  rw [ev_scale,hh,one_smul]

variable {G : Lattice X} {t u : ℝ} {ψ φ : Ket X}

/-- Canonical, with independently chosen attractive and repulsive ground vectors. -/
theorem Ground.compare (h : Ground G (spinOrder X) t u ψ)
    (h' : Ground G (spinOrder X) t (-u) φ)
    (he : Even (Fintype.card X)) (hc : G.Connected) (ht : 0 < t) (hu : 0 < u) (m : Matching G)
    (A : Operator X) :
    ev φ A = ev ψ (act (Electron.shiba G (spinOrder X)) A) := by
  have hg := (h.shiba_ground he (h.repulsive_singlet he hc ht hu m)).1
  rw [hg.agree h' (hg.attractive_unique he hc ht hu m h'),ev_post]
  rfl

theorem Ground.condensate (h : Ground G (spinOrder X) t u ψ)
    (h' : Ground G (spinOrder X) t (-u) φ)
    (he : Even (Fintype.card X)) (hc : G.Connected) (ht : 0 < t) (hu : 0 < u) (m : Matching G) :
    p (spinOrder X) φ = 2/3 * q G (spinOrder X) ψ := by
  rw [p,h.compare h' he hc ht hu m,(shiba_gate G _).act_mul,shiba_field_adj,shiba_field]
  exact (h.repulsive_singlet he hc ht hu m).plus_minus G

def pseudoAlong (G : Lattice X) (o : Ordering X) (a : ℝ × ℝ × ℝ) : Operator X :=
  (a.1:ℂ) • pseudoX o + (a.2.1:ℂ) • pseudoY o + (a.2.2:ℂ) • pseudoZ G o

theorem shiba_along (G : Lattice X) (o : Ordering X) (a : ℝ × ℝ × ℝ) :
    act (shiba G o) (pseudoAlong G o a) = along G o a := by
  simp only [pseudoAlong,along,act_add,act_smul,shiba_x,shiba_y,shiba_z]

namespace Square

variable {L : ℕ} {he : Even (L+3)} {v w : Ket (Site L)}

abbrev GS (he : Even (L+3)) := Ground (squareBox he) (spinOrder (Site L))
abbrev Q (he : Even (L+3)) := q (squareBox he) (spinOrder (Site L))
abbrev P (v : Ket (Site L)) := p (spinOrder (Site L)) v

theorem nonempty (he : Even (L+3)) (t u : ℝ) : ∃ v, GS he t u v := ground_exists _ _ _ _

theorem singlet (h : GS he t u v) (ht : 0 < t) (hu : 0 < u) :
    Singlet (spinOrder (Site L)) v :=
  h.repulsive_singlet (volume_even he) (square_connected he) ht hu (squareMatching he)

theorem unique (h : GS he t u v) (h' : GS he t u w) (ht : 0 < t) (hu : 0 < u) :
    ∃ z : ℂ, w = z • v :=
  h.repulsive_unique (volume_even he) (square_connected he) ht hu (squareMatching he) h'

theorem attractive_singlet (h : GS he t (-u) w) (ht : 0 < t) (hu : 0 < u) :
    Singlet (spinOrder (Site L)) w :=
  h.attractive_singlet (volume_even he) (square_connected he) ht hu (squareMatching he)

theorem attractive_unique (h : GS he t (-u) v) (h' : GS he t (-u) w) (ht : 0 < t) (hu : 0 < u) :
    ∃ z : ℂ, w = z • v :=
  h.attractive_unique (volume_even he) (square_connected he) ht hu (squareMatching he) h'

theorem condensate (h : GS he t u v) (h' : GS he t (-u) w) (ht : 0 < t) (hu : 0 < u) :
    P w = 2/3 * Q he v :=
  h.condensate h' (volume_even he) (square_connected he) ht hu (squareMatching he)

theorem transfer (h : GS he t u v) (h' : GS he t (-u) w) (ht : 0 < t) (hu : 0 < u)
    (A : Operator (Site L)) :
    ev w A = ev v (act (shiba (squareBox he) (spinOrder (Site L))) A) :=
  h.compare h' (volume_even he) (square_connected he) ht hu (squareMatching he) A

theorem pseudo (h : GS he t u v) (h' : GS he t (-u) w) (ht : 0 < t) (hu : 0 < u)
    (a : ℝ × ℝ × ℝ) (k : ℕ) :
    moment w (pseudoAlong (squareBox he) (spinOrder _) a) k =
    moment v (along (squareBox he) (spinOrder _) a) k := by
  rw [moment,moment,transfer h h' ht hu,Gate.pow (shiba_gate _ _),shiba_along]

theorem cdw (h : GS he t u v) (h' : GS he t (-u) w) (ht : 0 < t) (hu : 0 < u) (k : ℕ) :
    moment w (charge (squareBox he) (spinOrder _)) k =
    2^k * moment v (Mz (squareBox he) (spinOrder _)) k := by
  rw [moment,moment,transfer h h' ht hu,Gate.pow (shiba_gate _ _),shiba_charge,smul_pow,ev_smul]
  simpa only [Complex.ofReal_pow,Complex.ofReal_ofNat] using
    Complex.re_ofReal_mul ((2:ℝ)^k) (ev v (Mz (squareBox he) (spinOrder _) ^ k))

end Square

end Hubbard.Electron
