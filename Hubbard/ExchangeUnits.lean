module

public import Hubbard.FullRead

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Record
namespace Canonical
open Record.Branch.Exterior
variable {p α δ : ℝ}

variable {X : Type} [Fintype X] {G : Lattice X} {o : Ordering X}
  {ρ Q : Operator X} {t u e x h a : ℝ} {ψ : Ket X}

def excess (G : Lattice X) (o : Ordering X) (t u e : ℝ) (ρ : Operator X) : ℝ :=
  value ρ (offset G o t u e) / (t^2/u)

theorem MatrixState.trace_nonneg (hρ : MatrixState o ρ) : 0 ≤ ρ.trace.re :=
  (Complex.nonneg_iff.mp hρ.pos.trace_nonneg).1

theorem MatrixState.excess_nonneg (hρ : MatrixState o ρ) (hu : 0 < u)
    (hg : Ground G o t u ψ) : 0 ≤ excess G o t u (energy G o t u ψ) ρ := by
  apply div_nonneg _ (by positivity)
  have h : Bound o 0 (offset G o t u (energy G o t u ψ)) 0 0 1 := by
    intro v hv hn
    rw [zero_mul,zero_add,one_mul,offset_unit _ _ _ _ _ hn]
    exact sub_nonneg.mpr (hg.2.2 v hn hv)
  simpa only [zero_mul,zero_add,one_mul] using h.positive le_rfl hρ

theorem in_exchange_units (hx : 1 ≤ x) (hu : 0 < u) (ht : 0 < t/u) (ht' : t/u ≤ 1)
    (hh : 0 < h) (hg : Ground G o t u ψ) (hρ : MatrixState o ρ)
    (hb : h*|value ρ Q| ≤ a * ρ.trace.re + latency x (t/u)/u *
      (value ρ (H G o t u) - energy G o t u ψ * ρ.trace.re)) :
    |value ρ Q| ≤ a/h * ρ.trace.re + excess G o t u (energy G o t u ψ) ρ/h := by
  have h₀ := hρ.excess_nonneg hu hg
  have ht₀ := (div_pos_iff_of_pos_right hu).mp ht
  unfold excess at h₀ ⊢
  have hv := (le_div_iff₀ (show 0 < t^2/u by positivity)).mp h₀
  rw [zero_mul] at hv
  rw [← offset_trace] at hb
  apply le_of_mul_le_mul_left _ hh
  refine hb.trans (le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (latency_bounds hx ht ht').2 hu.le) hv)) (le_of_eq ?_))
  field_simp

theorem signed_form (k : ℕ) (hp : 2 ≤ p) (hα : 0 ≤ α) (ha : α < 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {L l M b m : ℕ} {A t u h : ℝ} (he : Even (L+3)), 0 < u →
      Band l M b A (t/u) h x p α δ →
      ∀ {ψ : Ket (Site L)}, Ground (squareBox he) (spinOrder _) t u ψ →
      ∀ Q ∈ closedConvexHull ℝ (portfolio he k l M b m A x),
      ∀ {ρ : Operator (Site L)}, MatrixState (spinOrder _) ρ →
        |value ρ Q| ≤ (m*h*Real.exp (71*δ*x))*ρ.trace.re +
          excess (squareBox he) (spinOrder _) t u
            (energy (squareBox he) (spinOrder _) t u ψ) ρ / h := by
  filter_upwards [full_form k hp hα ha hd hd',eventually_ge_atTop (1:ℝ)] with x hw hx
  intro L l M b m A t u h he hu w ψ hg Q hQ ρ hρ
  have hh := (Real.exp_pos _).trans_le w.lo
  have ht := in_exchange_units hx hu w.ratio w.upper hh hg hρ (hw he hu w hg Q hQ hρ)
  rwa [show m*h^2*Real.exp (71*δ*x)/h = m*h*Real.exp (71*δ*x) by field_simp] at ht

end Canonical
end Hubbard.Electron
