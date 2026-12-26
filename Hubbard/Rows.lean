module

public import Hubbard.Fast

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

theorem Fast.of_volume {s : ℕ → Sample}
    (hl : Tendsto (fun n => (s n).L) atTop atTop)
    (hr : Tendsto (fun n => XY.volume (s n).L * (s n).rate) atTop (𝓝 0)) : Fast s := by
  have hp (n) : 0 < (s n).rate := div_pos (s n).ht (s n).hu
  refine ⟨⟨hl, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
    (fun n => (hp n).le) (fun n => ?_)⟩,hr⟩
  apply le_mul_of_one_le_left (hp n).le
  unfold XY.volume
  exact_mod_cast Fintype.card_pos

structure Rows (s : ℕ → ℕ → Sample) (l : ℕ → ℕ) : Prop where
  side : ∀ n m, (s n m).L = l n
  large : Tendsto l atTop atTop
  small : ∀ n, Tendsto (fun m => (s n m).rate) atTop (𝓝 0)

theorem rows_nonempty : ∃ s : ℕ → ℕ → Sample, Rows s (fun n => 2*n+1) := by
  have he (n : ℕ) : Even (2*n+1+3) := by rw [Nat.even_iff]; omega
  choose ψ hψ using fun n m : ℕ => Electron.Square.nonempty (he n) 1 (m+1)
  let s (n m : ℕ) : Sample := ⟨2*n+1,he n,1,m+1,one_pos,by positivity,ψ n m,hψ n m⟩
  exact ⟨s,fun _ _ => rfl,tendsto_atTop_mono (f:=fun n : ℕ => n)
    (g:=fun n => 2*n+1) (fun n => by omega) tendsto_id,
    fun _ => tendsto_one_div_add_atTop_nhds_zero_nat⟩

namespace Rows
variable {s : ℕ → ℕ → Sample} {l : ℕ → ℕ} (h : Rows s l)

include h

theorem diagonal {P : ℕ → ℕ → Prop} (hf : ∀ n, ∃ᶠ m in atTop, P n m) :
    ∃ g : ℕ → ℕ, Fast (fun n => s n (g n)) ∧ ∀ n, P n (g n) := by
  have hx (n : ℕ) : ∃ m : ℕ, XY.volume (l n) * (s n m).rate < 1 / (n+1:ℝ) ∧ P n m := by
    have ht := (h.small n).const_mul (XY.volume (l n))
    rw [mul_zero] at ht
    obtain ⟨m,hp,hr⟩ := ((hf n).and_eventually
      (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/(n+1:ℝ) by positivity)))).exists
    exact ⟨m,hr,hp⟩
  choose g hg hp using hx
  refine ⟨g, Fast.of_volume ?_ ?_,hp⟩
  · simp only [h.side]
    exact h.large
  simp only [h.side]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n => mul_nonneg (volume_pos _).le (div_pos (s n (g n)).ht (s n (g n)).hu).le)
    (fun n => (hg n).le)

theorem eventually {P : ℕ → ℕ → Prop}
    (hd : ∀ f g : ℕ → ℕ, Fast (fun n => s (f n) (g n)) →
      ∀ᶠ n in atTop, P (f n) (g n)) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop, P n m := by
  apply recover_eventual
  intro f hf
  by_cases he : ∃ n, ∀ᶠ m in atTop, P (f n) m
  · obtain ⟨n,hn⟩ := he
    exact ⟨fun _ => n,Eventually.of_forall fun _ => hn⟩
  have hr : Rows (s ∘ f) (l ∘ f) :=
    ⟨fun n m => h.side _ _,h.large.comp hf,fun n => h.small (f n)⟩
  obtain ⟨g,hg,hp⟩ := hr.diagonal (P:=fun n m => ¬P (f n) m) fun n =>
    not_eventually.mp (fun hn => he ⟨n,hn⟩)
  obtain ⟨i,hi⟩ := (hd f g hg).exists
  exact (hp i hi).elim

theorem iterated {F : ℕ → ℕ → ℝ} {r : ℝ}
    (hd : ∀ f g : ℕ → ℕ, Fast (fun n => s (f n) (g n)) →
      Tendsto (fun n => F (f n) (g n)) atTop (𝓝 r)) :
    Tendsto (fun n => liminf (F n) atTop) atTop (𝓝 r) ∧
      Tendsto (fun n => limsup (F n) atTop) atTop (𝓝 r) := by
  have hx {a b : ℝ} (ha : a < r) (hb : r < b) :
      ∀ᶠ n in atTop, a ≤ liminf (F n) atTop ∧ liminf (F n) atTop ≤ limsup (F n) atTop ∧
        limsup (F n) atTop ≤ b := by
    have he := h.eventually (P:=fun n m => F n m ∈ Set.Ioo a b) fun f g hg =>
      (hd f g hg).eventually (Ioo_mem_nhds ha hb)
    filter_upwards [he] with n hn
    have h₁ : ∀ᶠ m in atTop, a ≤ F n m := hn.mono fun _ e => e.1.le
    have h₂ : ∀ᶠ m in atTop, F n m ≤ b := hn.mono fun _ e => e.2.le
    have h₃ := isBoundedUnder_of_eventually_le h₂
    have h₄ := isBoundedUnder_of_eventually_ge h₁
    exact ⟨le_liminf_of_le h₃.isCoboundedUnder_ge h₁, liminf_le_limsup h₃ h₄,
      limsup_le_of_le h₄.isCoboundedUnder_le h₂⟩
  constructor <;> apply tendsto_order.mpr <;> constructor
  · intro a ha
    obtain ⟨c,hac,hcr⟩ := exists_between ha
    exact (hx hcr (lt_add_one r)).mono fun _ he => hac.trans_le he.1
  · intro b hb
    obtain ⟨c,hrc,hcb⟩ := exists_between hb
    exact (hx (sub_one_lt r) hrc).mono fun _ he => (he.2.1.trans he.2.2).trans_lt hcb
  · intro a ha
    obtain ⟨c,hac,hcr⟩ := exists_between ha
    exact (hx hcr (lt_add_one r)).mono fun _ he => hac.trans_le (he.1.trans he.2.1)
  · intro b hb
    obtain ⟨c,hrc,hcb⟩ := exists_between hb
    exact (hx (sub_one_lt r) hrc).mono fun _ he => he.2.2.trans_lt hcb

theorem scalar :
    Tendsto (fun n => liminf (fun m => (s n m).Q) atTop) atTop (𝓝 (R^2)) ∧
    Tendsto (fun n => limsup (fun m => (s n m).Q) atTop) atTop (𝓝 (R^2)) :=
  h.iterated (F:=fun n m => (s n m).Q) fun _ _ hf => hf.scalar

theorem moments (k : ℕ) :
    Tendsto (fun n => liminf (fun m => (s n m).M k) atTop) atTop (𝓝 (unifMoment R k)) ∧
    Tendsto (fun n => limsup (fun m => (s n m).M k) atTop) atTop (𝓝 (unifMoment R k)) :=
  h.iterated (F:=fun n m => (s n m).M k) fun _ _ hf => hf.moments k

theorem pair (w : ∀ n m, (s n m).Attractive) :
    Tendsto (fun n => liminf (fun m => (s n m).P (w n m)) atTop) atTop (𝓝 (2*R^2/3)) ∧
    Tendsto (fun n => limsup (fun m => (s n m).P (w n m)) atTop) atTop (𝓝 (2*R^2/3)) :=
  h.iterated (F:=fun n m => (s n m).P (w n m)) fun f g hf => hf.pair (fun n => w (f n) (g n))

end Rows

theorem fast_nonempty : ∃ s, Fast s := by
  obtain ⟨s,hs⟩ := rows_nonempty
  obtain ⟨g,hg,_⟩ := hs.diagonal (P:=fun _ _ => True)
    (fun _ => (Eventually.of_forall (fun _ => True.intro)).frequently)
  exact ⟨_,hg⟩

end Hubbard
