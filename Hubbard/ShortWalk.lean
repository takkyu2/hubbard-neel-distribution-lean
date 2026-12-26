module

public import Hubbard.PlaneProduct

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY Finset
open scoped ComplexConjugate
namespace Hubbard.Electron
open Fermion
namespace Readout
open Rotations Record Record.Signal Trig
variable {X : Type} [Fintype X] {G : Lattice X} {a : Vector}
  {Y : Finset X} {H : ℕ} {b x ξ A B θ : ℝ} {f g : Space X → ℂ}
variable {p : Plane} {σ : ℝ} {w v : X → ℝ} {C : Space X → Prop}
variable {i j l : X} {m n k : ℕ}

def Short (G : Lattice X) (Y : Finset X) (i j : X) (n : ℕ) :=
  i = j ∨ ∃ d, Current.Walk G Y i j d ∧ d ≤ n

theorem Short.mono (h : Short G Y i j n) (hl : n ≤ m) : Short G Y i j m := by
  rcases h with h|⟨d,hw,hd⟩
  · exact .inl h
  exact .inr ⟨d,hw,hd.trans hl⟩

theorem Short.advance (h : Short G Y i j n) (hj : j ∈ Y) (hl : l ∈ Y)
    (hw : 0 < multiplicity G j l) : Short G Y i l (n+1) := by
  by_cases he : i = l
  · exact .inl he
  by_cases hjl : j = l
  · subst l;exact h.mono (by omega)
  rcases h with rfl|⟨d,hd,hn⟩
  · exact .inr ⟨1,.adjacent hj hl he hw,by omega⟩
  exact .inr ⟨d+1,.step hd hl hjl he hw,by omega⟩

theorem Short.join (h : Short G Y i j n) (g : Short G Y j l m) : Short G Y i l (n+m) := by
  rcases g with rfl|⟨d,hd,hm⟩
  · exact h.mono (by omega)
  suffices hh : Short G Y i l (n+d) from hh.mono (by omega)
  clear hm
  induction hd with
  | adjacent hj hl _ hw => exact h.advance hj hl hw
  | step hd hl _ _ hw ih => exact ih.advance (Current.ends G hd).2.1 hl hw

theorem Short.symm (h : Short G Y i j n) : Short G Y j i n := by
  rcases h with rfl|⟨d,hd,hn⟩
  · exact .inl rfl
  suffices hh : Short G Y j i d from hh.mono hn
  clear hn
  induction hd with
  | adjacent hi hj h hw => exact .inr ⟨1,.adjacent hj hi h.symm (Charge.reverse_hit hw),le_rfl⟩
  | @step j k d hd hl hj _ hw ih =>
    have hh : Short G Y k j 1 :=
      .inr ⟨1,.adjacent hl (Current.ends G hd).2.1 hj.symm (Charge.reverse_hit hw),le_rfl⟩
    rw [add_comm]
    exact hh.join ih

theorem Short.route (h : Short G Y i j n) (hl : 4*n+1 ≤ H) : route G Y H i j := by
  rcases h with h|⟨d,hd,hn⟩
  · exact .inl h
  exact .inr ⟨d,hd,by omega⟩

end Readout
end Hubbard.Electron
