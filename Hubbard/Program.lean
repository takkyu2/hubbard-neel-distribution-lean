module

public import Hubbard.Script
public import Hubbard.TransportDisk

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Signal
open Pieces Motion Script
variable {D J : Type} {L d : ℕ} {he : Even (L+3)}
    {t u e T r b c : ℝ} {w : Script D}

structure Program (X D : Type) where
  I : Type
  fin : Fintype I
  coeff : I → ℂ
  input : I → Input X D

attribute [instance] Program.fin

namespace Program
variable (M : Program X D)

def bank (n : ℕ) : Bank (GridGroup X D n) :=
  ⟨M.I,M.fin,M.coeff,fun i => key n (M.input i)⟩

def localTo (Y : Finset X) := ∀ i, Bound Y (M.input i)

def unitary := ∀ i, Pure (M.input i)

def variation : ℝ := ∑ i, ‖M.coeff i‖

def cost (t u T : ℝ) (w : Script D) :=
  ∑ i, 2*‖M.coeff i‖*Real.exp (expense t u T w (M.input i))

def output (G : Lattice X) (t u e : ℝ) (w : Script D) :=
  ∑ i, M.coeff i • view G t u e w (M.input i)

def opposite (G : Lattice X) (t u e : ℝ) (w : Script D) :=
  ∑ i, conj (M.coeff i) • view G t u e w (mirror (M.input i))

def err (G : Lattice X) (t u e : ℝ) (w : Script D) (V : Operator X) :=
  let A := -generator G t u e
  ‖transport A ((duration w/2:ℝ):ℂ) V -
    Complex.I • ((M.output G t u e w + M.opposite G t u e w) * U A (-(duration w:ℂ)))‖

variable {M} (G : Lattice X) (t u e T : ℝ)

theorem cost_limit {M : Program (Site L) D} (h : M.unitary) :
    Tendsto (fun n => Bank.effort t u (deck n w) (M.bank n) T) atTop (𝓝 (M.cost t u T w)) := by
  unfold Bank.effort cost bank
  apply tendsto_finsetSum
  intro i _
  exact tendsto_const_nhds.mul ((h i).expenses t u T).rexp

theorem out_limit (h : M.unitary) :
    Tendsto (fun n => (M.bank n).mix (run G t u e (deck n w))) atTop
      (𝓝 (Complex.I • (M.output G t u e w + M.opposite G t u e w))) := by
  rw [output,opposite,← Finset.sum_add_distrib,Finset.smul_sum]
  unfold Bank.mix bank
  apply tendsto_finsetSum
  intro i _
  rw [smul_add,smul_smul,smul_smul,mul_comm Complex.I,mul_comm Complex.I]
  exact (((h i).views G t u e).const_smul _).add (((h i).inverses G t u e).const_smul _)



theorem err_limit {M : Program (Site L) D} (h : M.unitary) (V : Operator (Site L)) :
    Tendsto (fun n => gap he t u e (deck n w) (M.bank n) V) atTop
      (𝓝 (M.err (squareBox he) t u e w V)) := by
  let A := -generator (squareBox he) t u e
  have ho := (out_limit (w:=w) (squareBox he) t u e h).mul_const (U A (-(duration w:ℂ)))
  have hv := (tendsto_const_nhds (x:=transport A ((duration w/2:ℝ):ℂ) V) |>.sub ho).norm
  rw [smul_mul_assoc] at hv
  simp only [gap,half,length_deck,err,transport,U,A,neg_smul,smul_neg,neg_neg,
    Complex.coe_smul] at hv ⊢
  exact hv

end Program



def Stable (he : Even (L+3)) (Y : Finset (Site L)) (t u e T r : ℝ) (V : Operator (Site L)) :=
  ∀ {S I : Type} [CommGroup S] [Fintype S] [Fintype I] (F : I → Bank S) (k : ℕ),
    Mobile F he Y k t u e T r V

structure Plan (he : Even (L+3)) (Y : Finset (Site L)) (t u e T r b c : ℝ)
    (w : Script D) (V : Operator (Site L)) (M : Program (Site L) D) : Prop where
  localTo : M.localTo Y
  unitary : M.unitary
  variation : 2*M.variation*Real.exp 1 ≤ r
  stable : Stable he Y t u e T r V
  cost : M.cost t u T w < b
  err : M.err (squareBox he) t u e w V < c

theorem program_order [Fintype J] [Fintype D]
    {Z : J → Finset (Site L)} {W : J → Operator (Site L)}
    (hu : 0 ≤ u) (hg : (generator (squareBox he) t u e).PosSemidef)
    (hw : IsSelfAdjoint (∑ j, W j)) (hm : ∀ i j, Commute (W i) (W j))
    (hd : Apart Z d) (hr : 0 ≤ r) (hr' : 2*r ≤ 1) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hR : T * speed t u 1 ≤ 1/2) (ht : duration w + duration w/2 ≤ T)
    (hx : ∀ i, ∃ M, Plan he (Z i) t u e T r b c w (W i) M) :
    ∑ j, W j ≤ (Fintype.card J * Flip.price d r (r+b) c) • (1 : Operator (Site L)) +
      duration w • generator (squareBox he) t u e := by
  choose M hM using hx
  have ht1 : ∀ᶠ n in atTop, ∀ i,
      Bank.effort t u (deck n w) ((M i).bank n) T ≤ b :=
    eventually_all.mpr fun i =>
      (Program.cost_limit t u T (hM i).unitary).eventually_le_const (hM i).cost
  have ht2 : ∀ᶠ n in atTop, ∀ i,
      gap he t u e (deck n w) ((M i).bank n) (W i) ≤ c :=
    eventually_all.mpr fun i =>
      (Program.err_limit t u e (hM i).unitary (W i)).eventually_le_const (hM i).err
  obtain ⟨n,hn,hk⟩ := (ht1.and ht2).exists
  let F i := (M i).bank n
  let : Fintype (GridGroup (Site L) D n) := Fintype.ofFinite _
  have hs : Home F Z (deck n w) := fun j l => ((hM j).localTo l).inside
  have hv : ∀ i, (F i).normCost ≤ r := fun i => (hM i).variation
  have HH := separated_order hu hg hw hm hs hd hr hr' hb hc hR
    (by rwa [length_deck]) hv (fun i => (hM i).stable F d) hn hk
  rwa [length_deck] at HH

end Signal
end Record
end Hubbard.Electron
