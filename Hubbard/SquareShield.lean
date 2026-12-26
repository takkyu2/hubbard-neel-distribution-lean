module

public import Hubbard.GridCharge

@[expose] public section
noncomputable section
open Classical Filter Topology XY
namespace Hubbard
open Electron Electron.Exchange
namespace LocalTurn
namespace Patch
variable {L R T : ℕ} (he : Even (L+3))
local notation "Y" => Site L
local notation "Γ" => squareBox he
variable {x y z : Site L}

def Wide (L R : ℕ) := 2*(R+1) < L+3

theorem cast_small (h : Wide L R) {a b : ℤ} (ha : -(R:ℤ)-1 ≤ a ∧ a ≤ R+1)
    (hb : -(R:ℤ)-1 ≤ b ∧ b ≤ R+1) (hm : (a : Coord L) = (b : Coord L)) : a=b := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) (L+3)).mp (by rw [Int.cast_sub,hm,sub_self])
  by_contra hh
  have hx := Int.natAbs_dvd_natAbs.mpr hd
  have hv := Nat.le_of_dvd (by omega : 0 < (a-b).natAbs) hx
  unfold Wide at h
  omega

theorem inject (h : Wide L R) {a b : Cell} (ha : a ∈ Halo.offsets (R+1))
    (hb : b ∈ Halo.offsets (R+1)) (hm : project L a = project L b) : a = b := by
  simp only [Halo.offsets,Finset.mem_product,Finset.mem_Icc,Nat.cast_add,Nat.cast_one] at ha hb
  exact Prod.ext (cast_small h (by omega) (by omega) (congrArg Prod.fst hm))
    (cast_small h (by omega) (by omega) (congrArg Prod.snd hm))

abbrev Region (R : ℕ) := ↥(Halo.offsets R)

theorem step_mem (p : Region R) (b : Bool) : p.val + step b ∈ Halo.offsets (R+1) := by
  have hp := p.property
  simp only [Halo.offsets,Finset.mem_product,Finset.mem_Icc] at hp
  cases b <;> simp [Halo.offsets,step] <;> omega

theorem offset_mem (p : Region R) : p.val ∈ Halo.offsets (R+1) := by
  have hp := p.property
  simp only [Halo.offsets,Finset.mem_product,Finset.mem_Icc] at hp
  simp [Halo.offsets]
  omega

def place (x : Y) (h : Wide L R) : Region R ↪ Y :=
  ⟨fun p => x+project L p.val,fun p q heq => Subtype.ext
    (inject h (offset_mem p) (offset_mem q) (add_left_cancel heq))⟩

def internal (R : ℕ) (p q : Region R) (b : Bool) := q.val = p.val + step b

def parity (R : ℕ) (s : ℝ) (p : Region R) := s * Square.stagger p.val

theorem covers (x : Y) (h : Wide L R) :
    Halo.box x R = Finset.univ.map (place x h) := by
  ext i
  rw [Halo.box,Finset.mem_image,Finset.mem_map]
  constructor
  · rintro ⟨p,hp,hp'⟩
    exact ⟨⟨p,hp⟩,Finset.mem_univ _,hp'⟩
  rintro ⟨p,_,hp⟩
  exact ⟨p.val,p.property,hp⟩

theorem chart (x : Y) (h : Wide L R) :
    Chart he (Halo.box x R) (place x h) (parity R (Torus.sign x)) (internal R) := by
  refine ⟨covers x h,?_,?_⟩
  · intro p
    change Torus.sign (x + project L p.val) = _
    rw [Torus.sign_add he,Torus.sign_project he]
    rfl
  intro p q b
  change q.val = p.val + step b ↔ x+project L q.val = x+project L p.val + project L (step b)
  rw [add_assoc,← project_add,add_right_inj]
  exact ⟨fun hh => congrArg _ hh,inject h (offset_mem q) (step_mem p b)⟩

theorem other_center {L' : ℕ} (he' : Even (L'+3)) (x : Y) :
    ∃ y : Site L', Torus.sign y = Torus.sign x := by
  rcases mul_self_eq_one_iff.mp (Torus.sign_sq x) with hp|hp
  · exact ⟨project L' 0,by rw [hp,Torus.sign_project he',Square.stagger_zero]⟩
  exact ⟨project L' (step true),by rw [hp,Torus.sign_project he',Square.stagger_step]⟩

theorem mem_some (x y : Y) : ∃ R, y ∈ Halo.box x R := by
  let p := liftSite L (y-x)
  have hp : project L p = y-x := by simp [p,liftSite,project]; rfl
  refine ⟨p.1.natAbs + p.2.natAbs,Halo.mem.mpr ⟨p,by omega,by omega,?_⟩⟩
  rw [hp,add_sub_cancel]

def radius (x y : Y) := Nat.find (mem_some x y)

theorem within : radius x y ≤ R ↔ y ∈ Halo.box x R :=
  ⟨fun hn => Halo.mono (Nat.find_spec (mem_some x y)) hn, Nat.find_min' (mem_some x y)⟩

theorem radius_step (x y : Y) (b : Bool) :
    radius x ((squareBox he).next y b) ≤ radius x y + 1 ∧
      radius x y ≤ radius x ((squareBox he).next y b) + 1 :=
  ⟨within.mpr (Halo.triangle (within.mp le_rfl) (Halo.next he y b)),
    within.mpr (Halo.triangle (within.mp le_rfl) (Halo.symm (Halo.next he y b)))⟩

theorem outer_inside {y : Y} (h : y ∈ outer he (Halo.box x R)) :
    y ∈ Halo.box x (R+1) := by
  obtain ⟨hy,hn⟩ := Finset.mem_sdiff.mp h
  obtain ⟨e,he',h⟩ := Finset.mem_biUnion.mp hy
  have ht := (Finset.mem_filter.mp he').2
  have hz := Halo.next he e.1 e.2
  rcases Finset.mem_insert.mp h with rfl|h
  · exact Halo.triangle (ht.resolve_left hn) (Halo.symm hz)
  rw [Finset.mem_singleton] at h
  subst y
  exact Halo.triangle (ht.resolve_right hn) hz

def rise (T : ℕ) (x y : Y) := min T (radius x y - T)
def slope (T : ℕ) (x y : Y) : ℝ := 1/2 - (rise T x y:ℝ)/T

theorem high (h : y ∈ Halo.box x T) : slope T x y = 1/2 := by
  simp [slope,rise,Nat.sub_eq_zero_of_le (within.mpr h)]

theorem low (hT : 0 < T) (h : y ∉ Halo.box x (2*T)) : slope T x y = -(1/2) := by
  have hu : ¬ radius x y ≤ 2*T := mt within.mp h
  rw [slope,rise,min_eq_left (by omega : T ≤ radius x y - T),
    div_self (by positivity : (T:ℝ) ≠ 0)]
  norm_num

theorem step_price (x y : Y) (T : ℕ) (b : Bool) :
    |slope T x y - slope T x ((squareBox he).next y b)| ≤ 1/(T:ℝ) := by
  let z := (squareBox he).next y b
  have hz : radius x z ≤ radius x y + 1 ∧ radius x y ≤ radius x z + 1 := radius_step he x y b
  have h₁ : (rise T x y:ℝ) ≤ rise T x z + 1 := by
    exact_mod_cast (show rise T x y ≤ rise T x z + 1 by unfold rise; omega)
  have h₂ : (rise T x z:ℝ) ≤ rise T x y + 1 := by
    exact_mod_cast (show rise T x z ≤ rise T x y + 1 by unfold rise; omega)
  change |slope T x y - slope T x z| ≤ _
  rw [slope,slope,sub_sub_sub_cancel_left,← sub_div,abs_div,show |(T:ℝ)| = (T:ℝ) from abs_of_nonneg (Nat.cast_nonneg T)]
  exact div_le_div_of_nonneg_right (abs_le.mpr (by constructor <;> linarith)) (Nat.cast_nonneg _)

theorem smooth (x : Y) (ht : 0 < T) : Transverse.Smooth Γ (slope T x) := by
  intro e
  exact (step_price he x e.1 T e.2).trans
    (one_div_le_one_div_of_le zero_lt_one (by exact_mod_cast (show 1 ≤ T from ht)) |>.trans_eq (one_div_one))

theorem count (x : Y) (ht : 0 < T) : ((Halo.box x (2*T)).card:ℝ) ≤ 25*(T:ℝ)^2 := by
  have hh := Halo.card x (2*T)
  have hv : (2*(2*T)+1)^2 ≤ (5*T)^2 := Nat.pow_le_pow_left (by omega) _
  exact_mod_cast ((hh.trans hv).trans_eq (by ring : (5*T)^2 = 25*T^2))

theorem dirichlet (x : Y) (ht : 0 < T) : Transverse.dirichlet Γ (slope T x) ≤ 100 := by
  let I := Halo.box x (2*T)
  let E := Support.touch he I
  let p (e : Bond L) := (slope T x e.1 - slope T x (tip Γ e))^2
  have h₀ (e : Bond L) (_ : e ∈ Finset.univ) (h : e ∉ E) : p e = 0 := by
    have hd : ¬(e.1 ∈ I ∨ tip Γ e ∈ I) :=
      fun g => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)
    obtain ⟨h₁,h₂⟩ := not_or.mp hd
    unfold p
    rw [low ht h₁,low ht h₂,sub_self,zero_pow (by decide : 2 ≠ 0)]
  have hc : (E.card:ℝ) ≤ 100*(T:ℝ)^2 := by
    have h : (E.card:ℝ) ≤ I.card*4 := by exact_mod_cast Support.touch_le he I
    exact h.trans (by linarith only [count x ht])
  have hb (e : Bond L) (_ : e ∈ E) : p e ≤ (1/(T:ℝ))^2 := by
    unfold p
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (step_price he x _ _ e.2) 2
  change ∑ e, p e ≤ 100
  rw [← Finset.sum_subset (Finset.subset_univ E) h₀]
  have hh := Finset.sum_le_card_nsmul _ _ _ hb
  rw [nsmul_eq_mul] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (by field_simp))

def area (T : ℕ) := 25*(T:ℝ)^2

theorem shield (x : Y) (ht : 0 < T) {m : ℝ} (hm : 0 ≤ m)
    {v w : Y → ℝ} (hv : ∀ i, |v i| ≤ m) (hw : ∀ i, |w i| ≤ m)
    (ho : ∀ i, i ∉ Halo.box x T → v i = w i)
    (hz : ∀ i ∈ Halo.box x (2*T+1), w i = 0) :
    Shield he (Halo.box x (2*T)) (slope T x) v w m (area T) 100 := by
  have hh (i : Y) (hi : i ∉ Halo.box x (2*T)) : v i = w i :=
    ho i (fun h => hi (Halo.mono h (by omega)))
  refine ⟨by unfold area;positivity,count x ht,hm,hv,hw,hh,?_,?_,?_,smooth he x ht,
    dirichlet he x ht⟩
  · intro i hi
    rw [hh i (Finset.mem_sdiff.mp hi).2]
    exact hz i (outer_inside he hi)
  · intro i hi
    exact high (by_contra fun hn => hi (ho i hn))
  exact fun i hi => low ht (Finset.mem_sdiff.mp hi).2

end Patch
end LocalTurn
end Hubbard
