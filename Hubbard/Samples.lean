module

public import Hubbard.Born
public import Hubbard.ZWindow

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

/-- One arbitrary normalized canonical ground vector. L+3 is the physical side. -/
structure Sample where
  L : ℕ
  even : Even (L+3)
  t : ℝ
  u : ℝ
  ht : 0 < t
  hu : 0 < u
  v : Ket (Site L)
  gs : Electron.Square.GS even t u v

namespace Sample

variable (s : Sample)

abbrev sites := Site s.L
abbrev G := squareBox s.even
abbrev o := spinOrder s.sites
abbrev A := along s.G s.o
abbrev B := pseudoAlong s.G s.o
abbrev Q := q s.G s.o s.v
abbrev rate := s.t / s.u
abbrev Attractive := {w // Electron.Square.GS s.even s.t (-s.u) w}
abbrev P (w : s.Attractive) := p s.o w.val
abbrev μ := zDistribution s.G s.v s.gs.1
abbrev ν := (born s.v s.gs.1).measure (fun σ => 2 * zValue s.G σ)
abbrev M (k : ℕ) := Electron.moment s.v (Mz s.G s.o) k
abbrev component (a : ℝ × ℝ × ℝ) (k : ℕ) := Electron.moment s.v (s.A a) k

theorem at_nonempty : Nonempty s.Attractive := by
  obtain ⟨w,hw⟩ := Electron.Square.nonempty s.even s.t (-s.u)
  exact ⟨w,hw⟩

theorem spin : Singlet s.o s.v := Electron.Square.singlet s.gs s.ht s.hu

theorem Q_bound : s.Q ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(s.spin.q_bound s.gs.1 s.G).1,(s.spin.q_bound s.gs.1 s.G).2.trans (by norm_num)⟩

theorem Q_eq : s.Q = 3 * s.M 2 := s.spin.q s.G

theorem pair (w : s.Attractive) : s.P w = 2/3 * s.Q :=
  Electron.Square.condensate s.gs w.2 s.ht s.hu

variable {a : ℝ × ℝ × ℝ}

theorem read_component (ha : Direction a) : Measured s.v (s.A a) s.μ :=
  Electron.Square.measured s.gs s.ht s.hu ha

theorem read_pseudo (w : s.Attractive) (ha : Direction a) : Measured w.val (s.B a) s.μ :=
  Electron.Square.measured_pseudo s.gs w.2 s.ht s.hu ha

theorem read_cdw (w : s.Attractive) : Measured w.val (charge s.G s.o) s.ν :=
  Electron.Square.measured_charge s.gs w.2 s.ht s.hu

theorem component_eq (ha : Direction a) (k : ℕ) : s.component a k = s.M k :=
  congrArg Complex.re (s.spin.along_eq s.G ha k)

def win (b : ℕ) : Site b → s.sites := fun x => project s.L (liftSite b x)

def W (b k : ℕ) : ℝ :=
  Window.localMean (born s.v s.gs.1) (zSign s.G) (s.win b) k

theorem estimate (b k : ℕ) :
    (s.W b k - s.M k)^2 ≤ (k:ℝ)^2 * (s.W b 2 - s.M 2) := by
  unfold M
  rw [zmoment _ _ _ s.gs.1,zmoment _ _ _ s.gs.1]
  exact Window.power_deviation _ _ _ (fun w x => (zSign_bound _ w x).trans (by norm_num)) _

theorem dominate (b : ℕ) : s.M 2 ≤ s.W b 2 := by
  have he := s.estimate b 2
  norm_num at he
  nlinarith [sq_nonneg (s.W b 2 - s.M 2)]

end Sample

/-- No rate restriction relates the two parameters. -/
structure Strong (s : ℕ → Sample) : Prop where
  volume : Tendsto (fun n => (s n).L) atTop atTop
  ratio : Tendsto (fun n => (s n).rate) atTop (𝓝 0)

theorem Strong.comp {s : ℕ → Sample} (hs : Strong s) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Strong (s ∘ f) := ⟨hs.volume.comp hf,hs.ratio.comp hf⟩

end Hubbard
