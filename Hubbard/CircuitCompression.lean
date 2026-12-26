module

public import Hubbard.NoTransit

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
open Mask
variable {o} {G : Lattice X} {d m n : ℕ}



theorem Circuit.slide (h : Circuit o G S d A) (hz : d=0) (x y : X) :
    ∃ B, Circuit o G S 0 B ∧ A * rail o false y x = rail o false y x * B := by
  induction h with
  | mask h =>
    obtain ⟨D,hD,he⟩ := h.rail o false y x
    exact ⟨D,.mask hD,he⟩
  | @flip i hi => exact ⟨_,.flip hi,(flip_comm o i y x).eq⟩
  | step _ _ _ => omega
  | mul _ _ ih ik =>
    obtain ⟨A,hA,he⟩ := ih (by omega)
    obtain ⟨B,hB,hf⟩ := ik (by omega)
    exact ⟨_,hA.mul hB,by rw [mul_assoc,hf,← mul_assoc,he,mul_assoc]⟩

theorem Circuit.first (h : Circuit o G S d A) (hd : 0<d) :
    ∃ x ∈ S, ∃ y ∈ S, 0 < multiplicity G x y ∧
      ∃ B, Circuit o G S (d-1) B ∧ A = rail o false y x * B := by
  induction h with
  | mask _ | flip _ => omega
  | @step x y hx hy hxy =>
    exact ⟨x,hx,y,hy,hxy,1,.mask (.one S),by rw [mul_one]⟩
  | @mul m n A B hA hB ih ik =>
    by_cases hm : 0<m
    · obtain ⟨x,hx,y,hy,hu,C,hC,he⟩ := ih hm
      rw [show m+n-1=m-1+n by omega]
      exact ⟨x,hx,y,hy,hu,_,hC.mul hB,by rw [he,mul_assoc]⟩
    obtain ⟨x,hx,y,hy,hu,C,hC,he⟩ := ik (by omega)
    obtain ⟨D,hD,hf⟩ := hA.slide (by omega) x y
    rw [show m+n-1=0+(n-1) by omega]
    exact ⟨x,hx,y,hy,hu,_,hD.mul hC,by rw [he,← mul_assoc,hf,mul_assoc]⟩



theorem Circuit.clean (h : Circuit o G S d A) :
    Circuit o G S d (Charge.clean S * A * Charge.clean S) :=
  ((Circuit.mask (.clean S)).prefix h rfl).mul (.mask (.clean S))

theorem Circuit.sandwich (h : Circuit o G S d A) :
    Aligned (Charge.clean S * A * Charge.clean S) := by
  intro i
  by_cases hi : i ∈ S
  · rw [Commute,SemiconjBy,← mul_assoc,← mul_assoc,clean_bad hi,zero_mul,zero_mul,
      mul_assoc _ (Charge.clean S) (bad i),← (clean_aligned S i).eq,clean_bad hi,mul_zero]
  exact away_local h.clean.boundary.2.2 hi



variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {Ω : Finset (Site L)} {V : Operator (Site L)}
local notation "Λ" => squareBox he

/-- Peel one hop from an arbitrary circuit, leaving a single aligned
insertion with strictly fewer down-spin hops. -/
theorem Circuit.compress (h : Circuit ω Λ Ω (d+1) V) :
    ∃ x ∈ Ω, ∃ y ∈ Ω, 0 < multiplicity Λ x y ∧ ∃ B,
      Circuit ω Λ Ω d B ∧ Aligned B ∧
        (-2:ℝ) • (Charge.clean Ω * V * Charge.clean Ω) =
          seat ω x y * bracket (spinGenerator he ω) B := by
  obtain ⟨x,hx,y,hy,hxy,C,hC,rfl⟩ := h.first (by omega)
  have hR := (Circuit.upRail hy hx).prefix hC rfl
  have hQ := Mask.Product.seat ω hy hx
  have hP := hR.sandwich
  refine ⟨x,hx,y,hy,hxy,_,(Circuit.mask hQ).prefix hR.clean rfl,
    fun i => (hQ.aligned i).mul_right (hP i),?_⟩
  simpa only [mul_assoc] using peel he ω hx hy hxy (C * Charge.clean Ω)



theorem Circuit.compressed_step (h : Circuit ω Λ Ω (d+1) V) :
    ∃ x ∈ Ω, ∃ y ∈ Ω, 0 < multiplicity Λ x y ∧ ∃ B,
      Circuit ω Λ Ω d B ∧
        Charge.clean Ω * V * Charge.clean Ω =
          oriented ω x y * (Charge.clean Ω * B * Charge.clean Ω) := by
  obtain ⟨x,hx,y,hy,hxy,C,hC,rfl⟩ := h.first (by omega)
  obtain ⟨a,ha⟩ := edge_witness he hxy
  have hn : x ≠ y := by
    have h' : a.1 ≠ tip Λ a := (squareBox he).ne _ _
    rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h'
    exact h'.symm
  refine ⟨x,hx,y,hy,hxy,_,((Circuit.upRail hy hx).prefix hC rfl).neg,?_⟩
  rw [← mul_assoc,relay ω hn hx hy]
  simp only [mul_assoc,neg_mul,mul_neg]

/-- No matrix element or path counting loss. Every circuit compresses to
one product of oriented exchanges and one product of on-site factors. -/
theorem Circuit.compressed_word (h : Circuit ω Λ Ω d V) :
    ∃ l : List (Site L × Site L), l.length = d ∧
    (∀ e ∈ l, e.1 ∈ Ω ∧ e.2 ∈ Ω ∧ 0 < multiplicity Λ e.1 e.2) ∧
    ∃ D, Mask.Product Ω D ∧
      Charge.clean Ω * V * Charge.clean Ω =
        (l.map (fun e => oriented ω e.1 e.2)).prod * (Charge.clean Ω * D) := by
  induction d generalizing V with
  | zero =>
    obtain ⟨D,hD,heq⟩ := h.no_steps
    exact ⟨[],rfl,by simp,D,hD,by simpa using heq⟩
  | succ n ih =>
    obtain ⟨x,hx,y,hy,hxy,B,hB,heq⟩ := h.compressed_step
    obtain ⟨l,hl,hh,D,hD,heq'⟩ := ih hB
    refine ⟨(x,y)::l,by simp [hl],?_,D,hD,?_⟩
    · intro e hg
      rcases List.mem_cons.mp hg with rfl|g
      · exact ⟨hx,hy,hxy⟩
      exact hh _ g
    rw [heq,heq',List.map_cons,List.prod_cons,mul_assoc]


end Charge
end Hubbard.Electron
