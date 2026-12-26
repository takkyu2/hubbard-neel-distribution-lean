module

public import Hubbard.ConvertField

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

def Peak (F : Operator M) (p : ℝ) :=
  (p • 1 - F).PosSemidef ∧ ∃ ψ : Ket M, mass ψ = 1 ∧ F *ᵥ ψ = (p:ℂ) • ψ

theorem peak_exists (hh : F.IsHermitian) : ∃ p, Peak F p := by
  obtain ⟨e,ψ,hψ,hp,he⟩ := bottom hh.neg
  have hz : -F - (e:ℂ) • 1 = (-e) • 1 - F := by rw [Complex.coe_smul,neg_smul]; abel
  rw [hz] at hp he
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at he
  exact ⟨-e,hp,ψ,hψ,by rw [Complex.coe_smul];exact he.symm⟩

def pressure (F : Operator M) : ℝ := if h : F.IsHermitian then (peak_exists h).choose else 0

theorem peak_pressure (hh : F.IsHermitian) : Peak F (pressure F) := by
  rw [pressure,dite_eq_left hh]
  exact (peak_exists hh).choose_spec

variable {p q : ℝ}

theorem Peak.rates (h : Peak F p) : Rates F p := by
  obtain ⟨hf,ψ,hψ,he⟩ := h
  exact ⟨low_eigen hψ he,high_bound hf⟩

theorem Peak.upper (h : Peak F p) (ψ : Ket M) : (ev ψ F).re ≤ p * mass ψ := by
  have hn : 0 ≤ (ev ψ (p • 1 - F)).re := h.1.re_dotProduct_nonneg _
  rw [ev_sub,← Complex.coe_smul,ev_smul,ev_one,Complex.sub_re,Complex.re_ofReal_mul,
    Complex.ofReal_re] at hn
  exact sub_nonneg.mp hn

theorem Peak.attained (h : Peak F p) : ∃ ψ : Ket M, mass ψ = 1 ∧ (ev ψ F).re = p := by
  obtain ⟨_,ψ,hψ,he⟩ := h
  have hz : ev ψ F = ev ψ ((p:ℂ) • 1) := by
    unfold ev
    rw [he,Matrix.smul_mulVec,Matrix.one_mulVec]
  refine ⟨ψ,hψ,?_⟩
  rw [hz,ev_smul,ev_one,hψ,Complex.ofReal_one,mul_one,Complex.ofReal_re]

theorem Peak.test (h : Peak F p) {ψ : Ket M} (hψ : mass ψ = 1) : (ev ψ F).re ≤ p := by
  simpa only [hψ,mul_one] using h.upper ψ

theorem Peak.compare (h : Peak F p) (k : Peak G q) (d : ℝ)
    (hh : ∀ ψ : Ket M, mass ψ = 1 → (ev ψ F).re = p → (ev ψ (F-G)).re ≤ d) :
    p ≤ q + d := by
  obtain ⟨ψ,hψ,he⟩ := h.attained
  have ht := hh ψ hψ he
  rw [ev_sub,Complex.sub_re,he] at ht
  linarith [k.test hψ]

theorem Peak.unique (h : Peak F p) (k : Peak F q) : p = q := by
  obtain ⟨ψ,hψ,he⟩ := h.attained
  obtain ⟨φ,hφ,hf⟩ := k.attained
  exact le_antisymm (he.symm.trans_le (k.test hψ)) (hf.symm.trans_le (h.test hφ))

theorem HiRate.gate {U : Operator M} (hu : IsGate U) (h : HiRate (act U F) p) :
    HiRate F p := by
  apply h.transfer (R := Uᴴ) (S := U) _ hu.rev
  rw [act,mul_assoc _ U Uᴴ,hu.rev,mul_one]

theorem LoRate.gate {U : Operator M} (hu : IsGate U) (h : LoRate (act U F) p) :
    LoRate F p := by
  apply h.transfer (R := U) (S := Uᴴ) _ hu
  rw [act,← mul_assoc,← mul_assoc,hu.rev,one_mul]

theorem Rates.gate {U : Operator M} (hu : IsGate U) (h : Rates (act U F) p) :
    Rates F p := ⟨h.1.gate hu,h.2.gate hu⟩

end Transverse
end Hubbard
