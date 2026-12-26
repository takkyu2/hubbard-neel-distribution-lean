module

public import Hubbard.PatchBackground
public import Hubbard.GridCharge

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

def indices (N : ℕ) (p : Site N) := (p.1.val, p.2.val)

theorem indices_mem (p : Site N) : indices N p ∈ range (N+3) ×ˢ range (N+3) :=
  mem_product.mpr ⟨mem_range.mpr (ZMod.val_lt p.1),mem_range.mpr (ZMod.val_lt p.2)⟩

def insertBox (x : Y) (hN : N+3 ≤ L+3) : Site N ↪ Y where
  toFun p := Tile.node x p.1.val p.2.val
  inj' := by
    intro p q hp
    have h : indices N p = indices N q :=
      Tile.nodes_inj x hN (indices_mem p) (indices_mem q) hp
    exact Prod.ext (ZMod.val_injective _ (congrArg Prod.fst h))
      (ZMod.val_injective _ (congrArg Prod.snd h))

theorem insert_mem (x : Y) (hN : N+3 ≤ L+3) (p : Site N) :
    insertBox x hN p ∈ Tile.points x (N+3) := mem_image.mpr ⟨_,indices_mem p,rfl⟩

def edgeMap (f : Site N ↪ Y) : Bond N ↪ Bond L where
  toFun p := (f p.1,p.2)
  inj' := fun _ _ h => Prod.ext (f.injective (congrArg Prod.fst h)) (congrArg (fun w : Bond L => w.2) h)

def seam (N : ℕ) : Finset (Bond N) :=
  univ.image (fun p : Coord N × Bool =>
    if p.2 then ((p.1,((N+2:ℕ) : Coord N)),true) else ((((N+2:ℕ) : Coord N),p.1),false))

theorem seam_card (N : ℕ) : (seam N).card ≤ 2*(N+3) := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,Fintype.card_bool,ZMod.card,mul_comm]

theorem cast_step (a : Coord N) (ha : a ≠ ((N+2:ℕ) : Coord N)) :
    (((a+1).val : Coord L)) = (a.val : Coord L)+1 := by
  have hx : a.val ≠ N+2 := by
    intro hc
    apply ha
    rw [← hc,ZMod.natCast_zmod_val]
  have hh := ZMod.val_lt a
  rw [show (a+1).val = a.val+1 by
    rw [show a+1 = ((a.val+1:ℕ):Coord N) by rw [Nat.cast_add_one,ZMod.natCast_zmod_val]]
    exact ZMod.val_natCast_of_lt (by omega),Nat.cast_add_one]

theorem step_eq (he : Even (L+3)) (he' : Even (N+3)) (x : Y) (hN : N+3 ≤ L+3)
    (e : Bond N) (he₀ : e ∉ seam N) :
    insertBox x hN (tip (squareBox he') e) = tip (squareBox he) (edgeMap (insertBox x hN) e) := by
  rcases e with ⟨⟨i,j⟩,b⟩
  cases b
  · have hi : i ≠ ((N+2:ℕ) : Coord N) := by
      rintro rfl
      exact he₀ (mem_image.mpr ⟨(j,false),mem_univ _,rfl⟩)
    change Tile.node x (i + (1:ℤ)).val (j + (0:ℤ)).val =
      Tile.node x i.val j.val + (((1:ℤ):Coord L),((0:ℤ):Coord L))
    rw [Int.cast_one,Int.cast_zero,add_zero,Tile.node,Tile.node,cast_step i hi,add_assoc]
    simp
  have hj : j ≠ ((N+2:ℕ) : Coord N) := by
    rintro rfl
    exact he₀ (mem_image.mpr ⟨(i,true),mem_univ _,rfl⟩)
  change Tile.node x (i + (0:ℤ)).val (j + (1:ℤ)).val =
    Tile.node x i.val j.val + (((0:ℤ):Coord L),((1:ℤ):Coord L))
  rw [Int.cast_zero,Int.cast_one,add_zero,Tile.node,Tile.node,cast_step j hj,add_assoc]
  simp

def middle (x : Y) (hN : N+3 ≤ L+3) :=
  (univ \ seam N).map (edgeMap (insertBox x hN))

theorem both (he : Even (L+3)) (he' : Even (N+3)) {e : Bond L} (h : e ∈ middle x hN) :
    e.1 ∈ Tile.points x (N+3) ∧ tip (squareBox he) e ∈ Tile.points x (N+3) := by
  obtain ⟨e,he₀,rfl⟩ := mem_map.mp h
  rw [← step_eq he he' x hN e (mem_sdiff.mp he₀).2]
  exact ⟨insert_mem x hN _,insert_mem x hN _⟩

theorem contact_count {R : Finset (Bond L)} (he : Even (L+3))
    (hR : ∀ e ∈ R, e.1 ∈ I ∧ tip (squareBox he) e ∈ I) :
    (contact he univ I).card + R.card ≤ 4*I.card := by
  let f : Y → ℝ := fun i => if i ∈ I then 1 else 0
  let C := contact he univ I
  have hh : (∑ e : Bond L, ((if e ∈ C then (1:ℝ) else 0) +
      (if e ∈ R then 1 else 0))) ≤ 4 * ∑ i, f i := by
    rw [← endpoints he]
    refine sum_le_sum fun e _ => ?_
    by_cases hr : e ∈ R
    · obtain ⟨h₁,h₂⟩ := hR e hr
      simp [f,h₁,h₂,hr,C,contact,Support.touch]
    by_cases hc : e ∈ C
    · rcases touches he hc with h|h <;> simp [hr,hc,f,h] <;> split <;> norm_num
    simp only [hr,hc,ite_false,f]
    split_ifs <;> norm_num
  simp only [sum_add_distrib,f,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one] at hh
  exact_mod_cast hh

theorem mid_sub (he : Even (L+3)) (he' : Even (N+3)) (x : Y) (hN : N+3 ≤ L+3) :
    middle x hN ⊆ contact he univ (Tile.points x (N+3)) := by
  intro e h
  exact mem_inter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,Or.inl (both he he' h).1⟩⟩

theorem edge_loss (he : Even (L+3)) (he' : Even (N+3)) (x : Y) (hN : N+3 ≤ L+3) :
    (contact he univ (Tile.points x (N+3)) \ middle x hN).card + (seam N).card ≤
      6 * (N+3) := by
  have hx := contact_count he (R:=middle x hN) (fun _ h => both he he' h)
  rw [Tile.nodes_card _ hN] at hx
  have hy := card_sdiff_add_card_eq_card (mid_sub he he' x hN)
  have hz : (middle x hN).card + (seam N).card = (N+3)^2 * 2 := by
    rw [middle,card_map,card_sdiff_add_card_eq_card (subset_univ _),card_univ,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,ZMod.card,sq]
  have h := seam_card N
  omega

end Seed
end Hubbard
