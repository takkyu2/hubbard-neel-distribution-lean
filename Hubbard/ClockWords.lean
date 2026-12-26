module

public import Hubbard.DensityWords
public import Hubbard.Records

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Current
open Record

variable {Ω : Set X}

theorem move_back {U : Operator X} (h : IsGate U) (A : Operator X) :
    act Uᴴ (act U A) = A := by
  simp only [act,Matrix.conjTranspose_conjTranspose]
  rw [← mul_assoc,← mul_assoc,h.rev,one_mul,mul_assoc,h.rev,mul_one]

theorem gate_value {U : Operator X} (h : IsGate U) (A : Slot X → Operator X)
    (w : List (Slot X)) : act U (value A w) = value (fun s => act U (A s)) w := by
  induction w with
  | nil => exact h.one
  | cons s w ih =>
    simp only [value,List.map_cons,List.prod_cons,h.act_mul] at ih ⊢
    rw [ih]

theorem Cost.gate {P U : Operator X} {B : Slot X → Operator X}
    {n k : ℕ} {b : ℝ} (h : Cost B Ω P n k b) (hu : IsGate U) :
    Cost (fun s => act U (B s)) Ω (act U P) n k b := by
  obtain ⟨I,F,w,c,hw,hc,rfl⟩ := h
  refine ⟨I,F,w,c,hw,hc,?_⟩
  simp only [act_sum,act_smul,gate_value hu]

def ringZ (i : X) := cp (pin i true) - cp (pin i false)

variable (G : Lattice X) (t u e : ℝ)
local notation "U" => shiba G (spinOrder X)

def generators (p : Slot X) :=
  if p.2 then bracket (generator G t u e) (ringZ p.1) else ringZ p.1

theorem Z_ring (i : X) : act U (ringZ i) = Z (spinOrder _) i := by
  rw [ringZ,act_sub,pin_single,pin_single,sign_single,Z_eq]

theorem shift_ring : act U (generator G t u e) = shifted G (spinOrder X) t u e := by
  rw [generator,act_sub,act_legs,act_smul,(shiba_gate ..).one]
  rfl

theorem gen_eq (p : Slot X) : act U (generators G t u e p) =
    alphabet G (spinOrder X) t u e p := by
  unfold generators alphabet
  split
  · simp only [bracket,act_sub,(shiba_gate ..).act_mul,shift_ring,Z_ring]
  exact Z_ring G _

theorem generate_ring (ht : 0 < t) {i j : X} {d : ℕ} (h : Walk G Ω i j d) :
    Cost (generators G t u e) Ω (act Uᴴ (twist (spinOrder X) i j))
      (4*d+1) (2*d) ((4/t)^(2*d)) := by
  have hp := (generate G (spinOrder X) t u e ht h).gate (shiba_gate G (spinOrder X)).adj
  simp only [← gen_eq,move_back (shiba_gate ..)] at hp
  exact hp

end Current
end Hubbard.Electron
