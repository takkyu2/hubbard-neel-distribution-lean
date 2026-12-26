module

public import Hubbard.PhaseRecovery
public import Hubbard.Families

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
open Pieces Script Motion Sampling TimedInput Support
variable {L m n H N k : ℕ} {he : Even (L+3)}
    {t u e T τ R ε η B b r d : ℝ} {a : Field (Site L)} {Y : Finset (Site L)}
    {K : Kit (2*(H*n)) n τ} {P : Operator (Site L)}

theorem cc_shiba (G : Lattice X) (o : Ordering X) :
    cc (shiba G o) = shiba G o := by
  have hh : cc (D (correction o down (eta G))) = D (correction o down (eta G)) := by
    ext i j : 1
    simp [cc_at,D,Matrix.diagonal,apply_ite conj,
      (correction_sign o down (signs G)).wave.real]
  have hp : cc (Fermion.P down : Operator X) = Fermion.P down := by
    ext i j : 1
    simp [cc_at,Fermion.P,apply_ite conj]
  rw [shiba,W,map_mul,hh,hp]

theorem cc_act (G : Lattice X) (o : Ordering X) (V : Operator X) :
    cc (act (shiba G o)ᴴ V) = act (shiba G o)ᴴ (cc V) := by
  have hh : cc (shiba G o)ᴴ = (shiba G o)ᴴ := by
    rw [← Matrix.star_eq_conjTranspose,cc_star,cc_shiba]
  simp only [act,map_mul,Matrix.conjTranspose_conjTranspose,hh,cc_shiba]

theorem cc_mono_word (o : Ordering X) (x y : X) (l : List X) :
    cc (Cube.monomial o x y l) = Cube.monomial o x y l := by
  simp only [Cube.monomial,map_mul,cc_twist]
  congr 1
  induction l with
  | nil => rw [Cube.diagonal_nil,map_one]
  | cons i l ih =>
    rw [Cube.diagonal_cons,map_mul,ih]
    simp [Current.Z,Electron.n,cc_bilinear]

variable (he : Even (L+3)) (e : ℝ)
local notation "Λ" => squareBox he
local notation "ω" => spinOrder (Site L)
local notation "Wg" => shiba Λ ω



/-- Extrapolation of the endpoint part with time displacement fixed by the larger grid. -/
theorem extract_test
    (hu : 0 < u) (ht : (4*τ+3*H*r)*Support.rate t u ≤ 1/2) (hc : 4*|u| * r ≤ 1/2)
    (hr : 0 < r) (hp : 0 < K.h.val) (hd : K.h.val < d) (hn : (n:ℝ)*d < r)
    (h : Current.Cost (Current.alphabet Λ ω t u e) Y P N k b) (hN : N ≤ H) :
    ∃ (F : Test (Site L) (2*(H*n))) (Q : Operator (Site L)), F.Local Y ∧
      F.variation ≤ Cube.expense N k n u K.h.val b ∧
      F.output Λ t u e K.h.val =
        Test.frame (-generator Λ t u e) ((2*(H*n):ℕ)*K.h.val/2) Q ∧
      ‖transport (-generator Λ t u e) ((4*τ:ℝ):ℂ) (act Wgᴴ P-Q)‖ ≤
        Cube.precision N k n u K.h.val b r d := by
  have hg := shiba_gate Λ ω
  have hh := h.gate hg.adj
  simp only [← Current.gen_eq,Current.move_back hg] at hh
  have hs : (‖((4*τ:ℝ):ℂ)‖+3*N*r)*Support.rate t u ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (by norm_num) K.hp)]
    exact le_trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hN) (by norm_num)) hr.le))
        (rate_nonneg t u)) ht
  obtain ⟨F,Q,hf,hv,ho,ha⟩ := Test.transport_quantify he t u e hu hh hr hs hc hp hd hn
  let l := H*n-N*n
  have hl : l+N*n=H*n := Nat.sub_add_cancel (Nat.mul_le_mul_right _ hN)
  have ht' : l+2*N*n+l = 2*(H*n) := by rw [Nat.mul_assoc]; omega
  refine ⟨Test.shift ht' (F.pad l),Q,(hf.pad l).shift ht',?_,?_,ha⟩
  · rw [Test.var_shift,Test.var_pad]
    exact hv
  rw [Test.out_shift,Test.out_pad,ho]
  let A := -generator Λ t u e
  change Test.frame A _ (Test.frame A _ Q) = Test.frame A _ Q
  rw [Test.frame_add,← add_mul,← Nat.cast_mul,← Nat.cast_add,hl]
  congr 1
  push_cast
  ring



theorem endpoint_mobile {x y : Site L} {l : List (Site L)}
    (hx : x ∈ Y) (hy : y ∈ Y) (hl : ∀ i ∈ l, i ∈ Y)
    (hk : l.length ≤ k) (hT : T*speed t u (k+2) ≤ 1/2) :
    Stable he Y t u e T 4 (act Wgᴴ (Cube.monomial ω x y l)) := by
  let Z : Finset (Site L) := insert x (insert y l.toFinset)
  have hs : In ω Z (Cube.monomial ω x y l) :=
    (Cube.twist_in ω (Y:=Z) (i:=x) (j:=y) (by simp [Z]) (by simp [Z])).mul
      (Cube.diagonal_in ω (l:=l) fun i hi => by simp [Z,hi])
  have hc : Z.card ≤ k+2 := by
    have h1 := Finset.card_insert_le x (insert y l.toFinset)
    have h2 := Finset.card_insert_le y l.toFinset
    have h3 := List.toFinset_card_le l
    unfold Z
    omega
  have hb : Z ⊆ Y := by
    intro i hi
    simp only [Z,Finset.mem_insert,List.mem_toFinset] at hi
    rcases hi with rfl|rfl|hi
    · exact hx
    · exact hy
    exact hl i hi
  have hg := shiba_gate Λ ω
  have ha : In ω Z (act Wg (act Wgᴴ (Cube.monomial ω x y l))) := by rwa [Cube.undo hg]
  have hm := (Cube.act_bound hg.adj _).trans (Cube.monomial_norm ω x y l)
  intro S I _ _ _ F d
  exact (Mobile.start (F:=F) (d:=d) (e:=e) (k+2) ha hc hb hT).mono (by linarith only [hm])



structure Setting (K : Kit (2*(H*n)) n τ) (k : ℕ) (t T R ε η r d : ℝ) : Prop where
  scale : Scale t 1 T R τ ε η n
  time : 4*τ+2*R ≤ T
  speed : T*Signal.speed t 1 (k+2) ≤ 1/2
  hop : 0 < t
  upper : t ≤ 1
  rate : (4*τ+3*H*r)*Support.rate t 1 ≤ 1/2
  cell : 4*r ≤ 1/2
  radius : 0 < r
  pos : 0 < K.h.val
  width : K.h.val < d
  depth : (n:ℝ)*d < r

theorem Setting.endpoint (s : Setting K k t T R ε η r d)
    {x y : Site L} {l : List (Site L)} {q : ℕ}
    (hw : Current.Walk Λ Y x y q) (hl : ∀ i ∈ l, i ∈ Y)
    (hN : 4*q+1+l.length ≤ H) :
    let P := act Wgᴴ (Cube.monomial ω x y l)
    ∃ (F : Test (Site L) (2*(H*n))) (Q : Operator (Site L)), F.Local Y ∧
      F.variation ≤ Cube.overhead H n t K.h.val ∧
      F.output Λ t 1 e K.h.val =
        Test.frame (-generator Λ t 1 e) ((2*(H*n):ℕ)*K.h.val/2) Q ∧
      ‖transport (-generator Λ t 1 e) ((4*τ:ℝ):ℂ) (P-Q)‖ ≤
        Cube.remainder H n t r d K.h.val := by
  have hh := Cube.monomial_cost ω Λ t 1 e s.hop hw hl
  obtain ⟨F,Q,hF,hv,ho,hq⟩ := extract_test he e (K:=K) zero_lt_one s.rate
    (by simpa using s.cell) s.radius s.pos s.width s.depth hh hN
  have hr : r ≤ 1 := by linarith [s.cell]
  have hd : 0 < d := s.pos.trans s.width
  have hn : (1:ℝ) ≤ n := by exact_mod_cast K.hn
  have h1 : K.h.val ≤ 1 := s.width.le.trans ((le_mul_of_one_le_left hd.le hn).trans (s.depth.le.trans hr))
  have h2 : 2*q ≤ H := by omega
  refine ⟨F,Q,hF,?_,ho,hq.trans (Cube.remainder_bound s.hop s.upper s.radius hr s.pos s.width hN h2)⟩
  exact (hv.trans (le_add_of_nonneg_left (by norm_num))).trans
    (Cube.overhead_bound s.hop s.upper s.pos h1 hN h2)



def labor (K : Kit (2*(H*n)) n τ) (t C : ℝ) :=
  allowance 4 C C (Real.exp (6*n)*Real.exp (6*n)*Cube.overhead H n t K.h.val)

def miss (K : Kit (2*(H*n)) n τ) (t R ε r d C : ℝ) :=
  let E := Cube.remainder H n t r d K.h.val
  E*Real.exp C + (4+E)*resolution n C τ R ε

variable {C : ℝ}

theorem Setting.recover (s : Setting K k t T R ε η r d)
    {x y : Site L} {l : List (Site L)} {q : ℕ}
    (hw : Current.Walk Λ Y x y q) (hl : ∀ i ∈ l, i ∈ Y) (hk : l.length ≤ k)
    (hN : 4*q+1+l.length ≤ H)
    (hloc : Local Y a) (ha : Slim a (η*ε*(τ*1/2)))
    (hC : tariff t 1 T η a Y (2*(H*n)) K.h.val ≤ C) :
    Recovers he Y t 1 e T K.script (act Wgᴴ (Cube.monomial ω x y l)*exp (device a))
      (labor K t C) (miss K t R ε r d C) := by
  obtain ⟨F,Q,hF,hv,ho,hq⟩ := s.endpoint he e hw hl hN
  obtain ⟨hx,hy,_⟩ := Current.ends Λ hw
  have h1 := s.scale.recover he e s.time hloc ha (by norm_num : (0:ℝ) ≤ 4)
    (endpoint_mobile he e (Y:=Y) hx hy hl hk s.speed)
    (by rw [cc_act,cc_mono_word]) hF ho hq
  have h0 := K.h.2
  have hb : budget t 1 T η a ≤ C := (le_add_of_nonneg_left (by positivity)).trans hC
  have hv0 : 0 ≤ F.variation := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hv1 := hv0.trans hv
  have hp := s.scale.hp
  have hr : 0 < R := lt_trans (by positivity) s.scale.ha
  have he' := s.scale.he
  have hE := (norm_nonneg _).trans hq
  refine h1.mono ?_ ?_
  · unfold labor allowance massBound
    gcongr
  unfold miss resolution loss
  dsimp only
  gcongr

end Signal
end Record
end Hubbard.Electron
