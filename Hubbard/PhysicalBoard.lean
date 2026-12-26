module

public import Hubbard.PhysicalPair
public import Hubbard.LocalDrop

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY hiding term energy tip contact
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Exchange Transverse LocalTurn
namespace Seed
variable {L : ℕ} {r p m : ℝ} {he : Even (L+3)}
local notation "Y" => Site L
local notation "Γ" => squareBox he
local notation "ω" => spinOrder Y
variable {A B : Operator (Site L)} {ψ : Ket (Site L)} {S : Finset (Bond L)}
variable {I J : Finset (Site L)} {C : Finset (Bond L)}
  {d δ a : ℝ} {N : ℕ} {he' : Even (N+3)} {F : Finset Cell}
  {V : Operator (Site L)} {f : Site N ↪ Site L}
variable {x : Site L} {hN : N+3 ≤ L+3}
variable {i j : Site L}

theorem patch_norm (F : Finset Cell) (hF : F.Nonempty) (f : Cell → Y) :
    ‖patch F physical f‖ ≤ 3 := by
  have hv : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr hF
  have h (i j : Cell) : ‖((Square.stagger i * Square.stagger j:ℝ):ℂ) • physical (f i) (f j)‖ ≤ 3 :=
    by rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_mul,Square.stagger_abs,
        Square.stagger_abs,one_mul,one_mul]; exact physical_norm _ _
  rw [patch,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (Bound.sum F _ (fun i _ =>
    Bound.sum F _ (fun j _ => h i j))) (by positivity)).trans_eq
  field_simp

theorem board_norm (F : Finset Cell) (hF : F.Nonempty) (f : Site N → Y) :
    ‖board F physical f‖ ≤ XY.volume N * 3 := by
  rw [board]
  apply (Bound.sum _ _ (fun u _ => patch_norm _ hF _)).trans_eq
  rw [card_univ]
  rfl

theorem board_inside (F : Finset Cell) {f : Site N → Y} (hi : ∀ i, f i ∈ I) :
    WithinSites I (board F physical f) := by
  apply within_sum
  intro u _
  apply WithinSites.scale
  apply within_sum
  intro i _
  apply within_sum
  intro j _
  exact WithinSites.scale (physical_inside (hi _) (hi _)) _

theorem play_board (hv : Decode Γ ω V) (f : Site N ↪ Y) (F : Finset Cell) :
    play (innerMap f) V (observed N F) = board F (auxiliary he) f := by
  simp only [observed,board,patch,Function.comp_apply,id_eq,play_sum,play_smul,play_pair hv]

theorem same_stagger (he' : Even (N+3)) (f : Site N ↪ Y) (u : Site N)
    {i j : Cell} (h : (f ∘ shiftMap N u) i = (f ∘ shiftMap N u) j) :
    Square.stagger i * Square.stagger j = 1 := by
  have ht : project N i = project N j := add_left_cancel (f.injective h)
  rw [Torus.parity he' i j ht,Square.stagger_unit]

theorem patch_value (F : Finset Cell) (f : Cell → Y) (A : Y → Y → Operator Y) (ψ : Ket Y) :
    (ev ψ (patch F A f)).re = ((F.card:ℝ)^2)⁻¹ *
      ∑ i ∈ F, ∑ j ∈ F, Square.stagger i * Square.stagger j * (ev ψ (A (f i) (f j))).re := by
  simp only [patch,ev_sum,ev_smul,Complex.re_ofReal_mul,Complex.re_sum]

theorem board_compare (he : Even (L+3)) (he' : Even (N+3))
    (hn : mass ψ = 1) (hs : Sparse ψ p) (hp : 0 ≤ p) (hF : F.Nonempty) (f : Site N ↪ Y) :
    (ev ψ (board F (auxiliary he) f)).re ≤
      (ev ψ (board F physical f)).re + XY.volume N * (8*p) := by
  have hv : (F.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hF).ne'
  rw [board,board,ev_sum,ev_sum,Complex.re_sum,Complex.re_sum]
  rw [show XY.volume N * (8*p) = ∑ _ : Site N, 8*p by rw [sum_const,card_univ,nsmul_eq_mul]; rfl,
    ← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [patch_value,patch_value]
  have hx : ((F.card:ℝ)^2)⁻¹ * (∑ _i ∈ F, ∑ _j ∈ F, 8*p) = 8*p := by
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    field_simp
  rw [← hx,← mul_add,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => pair_compare he hn hs hp
    (by rw [abs_mul,Square.stagger_abs,Square.stagger_abs,one_mul]) (same_stagger he' f u)

theorem difference {M : Type} [Fintype M] {φ : Wave M} {U B : Op M} {d b : ℝ}
    (hu : IsGate U) (hn : mass φ = 1) (hd : ‖U-1‖ ≤ d) (hb : ‖B‖ ≤ b) :
    |(ev (U *ᵥ φ) B).re - (ev φ B).re| ≤ 2*d*b := by
  have ha : ‖Uᴴ-1‖ ≤ d := by
    simpa only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one] using
      (Matrix.l2_opNorm_conjTranspose (U-1)).trans_le hd
  rw [ev_post,← Complex.sub_re,← ev_sub]
  apply ((Complex.abs_re_le_norm _).trans (Bound.unit hn _)).trans
  rw [show Uᴴ*B*U-B = (Uᴴ-1)*B*U + B*(U-1) by noncomm_ring]
  exact (Bound.add (Bound.mul (Bound.mul ha hb) (Bound.gate hu).le)
    (Bound.mul hb hd)).trans_eq (by ring)

def inhibit (F : Finset Cell) (δ : ℝ) (f : Site N → Y) :=
  ((-δ:ℝ):ℂ) • board F physical f

def capacity (N : ℕ) (δ : ℝ) := δ*(XY.volume N*3)

theorem inhibit_data (hd : 0 ≤ δ) (hF : F.Nonempty) {f : Site N → Y}
    (hi : ∀ i, f i ∈ I) :
    (inhibit F δ f).IsHermitian ∧ ‖inhibit F δ f‖ ≤ capacity N δ ∧
      WithinSites I (inhibit F δ f) := by
  refine ⟨?_,?_,WithinSites.scale (board_inside F hi) _⟩
  · rw [Matrix.IsHermitian,inhibit,Matrix.conjTranspose_smul,Complex.star_def,
      Complex.conj_ofReal,board_adj _ _ physical_adj]
  rw [inhibit,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_left (board_norm F hF f) hd

def error (N : ℕ) (m δ c : ℝ) :=
  δ * (XY.volume N * (8*allowed m c) + 2*(c*8)*(XY.volume N*3))

theorem witness (he' : Even (N+3)) (hv : Decode Γ ω V) (hr : 0 ≤ r)
    (hm : 0 ≤ m) (hd : 0 ≤ δ) (hF : F.Nonempty) (f : Site N ↪ Y) {c : ℝ}
    (hc : (C.card:ℝ) ≤ c) :
    Witness he C r m δ (error N m δ c) (inhibit F δ f)
      (play (innerMap f) V (observed N F)) := by
  intro φ hn hs
  have hb := board_compare he he' hn hs (by unfold allowed; positivity) hF f
  have hu := (abs_le.mp (difference (forward_gate he C r) hn
    (forward_diff he C hr) (board_norm F hF f))).1
  have ht : error N m δ C.card ≤ error N m δ c := by
    have hv := XY.volume_pos N
    unfold error allowed
    gcongr
  rw [inhibit,ev_smul,Complex.re_ofReal_mul,play_board hv]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht hr))
  unfold error
  linarith only [mul_le_mul_of_nonneg_left hb hd,mul_le_mul_of_nonneg_left hu hd]

end Seed
end Hubbard
