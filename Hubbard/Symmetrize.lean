module

public import Hubbard.Compact

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

def bar (ω : State) : State := fun w => conj (ω w)

section Reality
variable {X : Type} [Fintype X]

theorem real_word (w : Word X) (i j : Config X) :
    conj (wordOp w i j) = wordOp w i j := by
  induction w generalizing i j with
  | nil => simp [Matrix.one_apply]
  | cons p w ih =>
    obtain ⟨x,c⟩ := p
    simp [wordOp_cons, Matrix.mul_apply, ladder, apply_ite (conj : ℂ → ℂ), ih]

theorem bar_pure (ψ : Wave X) (w : Word X) :
    pureMoments (fun i => conj (ψ i)) w = conj (pureMoments ψ w) := by
  simp [pureMoments,ev,Matrix.mulVec,dotProduct,real_word]

theorem bar_local {ω : State} (h : Local ω) : Local (bar ω) := by
  intro X _ f
  let m := pull f ω
  have hm : m ∈ ensembles X := h X f
  obtain ⟨ψ,hψ⟩ := ensemble_family hm
  have he : (fun w => bar ω (relabel f w)) = family (fun j i => conj (ψ j i)) := by
    funext w
    change conj (m w) = _
    rw [hψ]
    simp only [family,Finset.sum_apply,map_sum,bar_pure]
  rw [he]
  apply family_normal
  rw [← he]
  simp [bar,h.valid.unit]

end Reality

theorem spin_bar (a b : ℝ) (ω : State) (w : Word Cell) :
    spin a b (bar ω) w = conj (spin a b ω w) := by
  induction w generalizing ω with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨x,c⟩ := p
    have he (p) : prependWord p (bar ω) = bar (prependWord p ω) := rfl
    simp only [spin,he,ih,map_add,map_sub,map_mul,map_pow,Complex.conj_ofReal,map_ofNat]

theorem phase_bar (z : ℂ) (ω : State) : phase z (bar ω) = bar (phase (conj z) ω) := by
  funext w
  have he : conj (wordPhase (fun _ : Cell => conj z) w) = wordPhase (fun _ => z) w := by
    induction w with
    | nil => simp [wordPhase]
    | cons p w ih =>
      obtain ⟨x,c⟩ := p
      cases c <;> simp only [wordPhase,List.map_cons,List.prod_cons,map_mul,
        starRingEnd_self_apply,Bool.false_eq_true,ite_true,ite_false] at ih ⊢ <;> simp [ih]
  simp [bar,phase,rotate,he]

theorem spin_mean {m n r : State} (a b : ℝ) (h : Mid r m n) : Mid (spin a b r) (spin a b m) (spin a b n) := by
  intro w
  induction w generalizing r m n with
  | nil => exact h []
  | cons v w ih =>
    obtain ⟨x,c⟩ := v
    have hh (p) : Mid (prependWord p r) (prependWord p m) (prependWord p n) := fun w => h (p++w)
    rw [spin,spin,spin,ih (hh _),ih (hh _),ih (hh _),ih h]
    ring

variable {ω η : State}

theorem HeisMin.bar (h : HeisMin ω) : HeisMin (Hubbard.bar ω) := by
  apply min_iff_energy.mpr
  refine ⟨⟨bar_local h.1.1,fun x w => congrArg conj (h.1.2 x w)⟩,?_⟩
  simpa only [heisEnergy,zz,corr,joint,Hubbard.bar,Complex.conj_re] using (min_iff_energy.mp h).2

theorem Isotropic.bar (h : Isotropic ω) : Isotropic (Hubbard.bar ω) := by
  constructor
  · intro z hz
    rw [phase_bar,h.azimuth _ (by simpa)]
  intro a b hs
  funext w
  rw [spin_bar,h.meridian _ _ hs]
  rfl

theorem Isotropic.mid (h : Isotropic ω) (k : Isotropic η) : Isotropic (midpoint ℝ ω η) := by
  constructor
  · intro z hz
    funext w
    have he : phase z (midpoint ℝ ω η) w = (phase z ω w + phase z η w)/2 := by
      simp only [phase,rotate,midpoint_apply]
      ring
    rw [he,h.azimuth _ hz,k.azimuth _ hz,midpoint_apply]
  intro a b hs
  funext w
  have ht := spin_mean a b (m := ω) (n := η) (r := midpoint ℝ ω η) (fun _ => midpoint_apply _ _ _) w
  rw [h.meridian _ _ hs,k.meridian _ _ hs,← midpoint_apply] at ht
  exact ht

end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

def flipY (x : Cell) : Cell := (x.1,-x.2)

def D4map (f : Cell → Cell) : Prop :=
  Function.Injective f ∧ (∀ x y, f (x+y) = f x + f y) ∧ f 0 = 0 ∧
    ∃ e : Equiv.Perm Bool, ∀ a, f (step a) = step (e a) ∨ f (step a) = -step (e a)

theorem d4_x : D4map flipX := by
  refine ⟨Function.LeftInverse.injective (g := flipX) (by intro x; simp [flipX]),
    by intros; simp [flipX,add_comm],rfl,Equiv.refl _,?_⟩
  intro a
  cases a <;> simp [flipX,step]

theorem d4_y : D4map flipY := by
  refine ⟨Function.LeftInverse.injective (g := flipY) (by intro x; simp [flipY]),
    by intros; simp [flipY,add_comm],rfl,Equiv.refl _,?_⟩
  intro a
  cases a <;> simp [flipY,step]

theorem d4_swap : D4map Prod.swap := by
  refine ⟨Prod.swap_injective,by intros; rfl,rfl,Equiv.swap true false,?_⟩
  intro a
  cases a <;> simp [step]

variable {ω η : State} {f : Cell → Cell}

theorem spatial_comp (f g : Cell → Cell) (ω : State) :
    spatial f (spatial g ω) = spatial (g ∘ f) ω := by
  funext w
  simp [spatial,relabel_comp]

theorem spatial_id (ω : State) : spatial id ω = ω := by
  funext w
  simp [spatial,relabel]

theorem spatial_mid (f) (ω η) : spatial f (midpoint ℝ ω η) =
    midpoint ℝ (spatial f ω) (spatial f η) := by
  funext w
  simp only [spatial,midpoint_apply]

theorem spatial_ti (h : TI ω) (hf : D4map f) : TI (spatial f ω) := by
  refine ⟨h.1.valid.restrict ⟨_,hf.1⟩,fun x w => ?_⟩
  have he : f ∘ (x+·) = (f x + ·) ∘ f := funext (hf.2.1 x)
  rw [spatial,relabel_comp,he,← relabel_comp,h.2]
  rfl

theorem Isotropic.spatial (h : Isotropic ω) (f) : Isotropic (Hubbard.spatial f ω) := by
  constructor
  · intro z hz
    funext w
    have he := congrFun (h.azimuth z hz) (relabel f w)
    simp only [phase,rotate,phase_relabel] at he
    exact he
  intro a b hab
  funext w
  have he := congrFun (h.meridian a b hab) (relabel f w)
  rw [spin_relabel] at he
  exact he

theorem zz_spatial (ω : State) (f : Cell → Cell) (x y) :
    zz (spatial f ω) x y = zz ω (f x) (f y) := rfl

theorem energy_z (h : TI ω) (hi : Isotropic ω) :
    heisEnergy ω = ∑ a, 3 * longitudinal ω (step a) := by
  unfold heisEnergy longitudinal
  exact Finset.sum_congr rfl fun a _ => by rw [isotropic_pair h hi]; ring

theorem spatial_min (h : HeisMin ω) (hi : Isotropic ω) (hf : D4map f) :
    HeisMin (spatial f ω) := by
  have ht := spatial_ti h.1 hf
  apply min_iff_energy.mpr
  refine ⟨ht,?_⟩
  rw [← (min_iff_energy.mp h).2,energy_z ht (hi.spatial f),energy_z h.1 hi]
  obtain ⟨_,_,h0,e,he⟩ := hf
  apply Fintype.sum_equiv e
  intro a
  rw [longitudinal,zz_spatial,h0]
  rcases he a with hx|hx
  · rw [hx]; rfl
  rw [hx]
  exact congrArg (3 * ·) (gram_symmetric (longitudinal_gram h.1) _)

structure RealMin (ω : State) : Prop where
  min : HeisMin ω
  iso : Isotropic ω
  real : bar ω = ω

theorem RealMin.mid (h : RealMin ω) (g : RealMin η) : RealMin (midpoint ℝ ω η) := by
  refine ⟨h.min.mid g.min,h.iso.mid g.iso,?_⟩
  funext w
  have hw : conj (ω w) = ω w := congrFun h.real w
  have hv : conj (η w) = η w := congrFun g.real w
  simp only [bar,midpoint_apply,map_div₀,map_add,map_ofNat,hw,hv]

theorem RealMin.spatial (h : RealMin ω) (hf : D4map f) : RealMin (Hubbard.spatial f ω) := by
  refine ⟨spatial_min h.min h.iso hf,h.iso.spatial f,?_⟩
  exact congrArg (Hubbard.spatial f) h.real

theorem real_min_exists (hs : SpinStable) : ∃ ω, RealMin ω := by
  obtain ⟨ω,h,hi⟩ := isotropic_min_exists hs
  refine ⟨_,⟨h.mid h.bar,hi.mid hi.bar,?_⟩⟩
  funext w
  simp [bar,midpoint_apply,add_comm,map_ofNat]

theorem spatial_project {f : Cell → Cell} (hf : Function.Involutive f) (ω : State) :
    spatial f (midpoint ℝ ω (spatial f ω)) = midpoint ℝ ω (spatial f ω) := by
  rw [spatial_mid,spatial_comp,show f ∘ f = id from funext hf,spatial_id,midpoint_comm]

theorem sym_min_exists_of_stable (hs : SpinStable) : ∃ ω, SymMin ω := by
  obtain ⟨ω,h⟩ := real_min_exists hs
  let ξ := midpoint ℝ ω (spatial flipX ω)
  have hx : RealMin ξ := h.mid (h.spatial d4_x)
  have ex : spatial flipX ξ = ξ := spatial_project (fun i => by simp [flipX]) ω
  let η := midpoint ℝ ξ (spatial flipY ξ)
  have hy : RealMin η := hx.mid (hx.spatial d4_y)
  have ey : spatial flipY η = η := spatial_project (fun i => by simp [flipY]) ξ
  have ex' : spatial flipX η = η := by
    unfold η
    rw [spatial_mid,spatial_comp,show flipY ∘ flipX = flipX ∘ flipY from rfl,← spatial_comp,ex]
  let ν := midpoint ℝ η (spatial Prod.swap η)
  have hn : RealMin ν := hy.mid (hy.spatial d4_swap)
  refine ⟨ν,⟨hn.min.1,(min_iff_energy.mp hn.min).2,hn.iso,?_,spatial_project Prod.swap_swap η,?_⟩⟩
  · unfold ν
    rw [spatial_mid,spatial_comp,show Prod.swap ∘ flipX = flipY ∘ Prod.swap from rfl,
      ← spatial_comp,ex',ey]
  unfold timeReverse
  rw [hn.iso.meridian 0 1 (by norm_num)]
  exact hn.real

end Hubbard
