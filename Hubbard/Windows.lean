module

public import Hubbard.Box
public import Hubbard.Fields

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

namespace Sample
open XY.Square
variable (s : Sample)

def V : Operator s.sites := (decode s.G s.o).choose
theorem dec : Decode s.G s.o s.V := (decode s.G s.o).choose_spec

def encoded : Ket s.sites := s.V *ᵥ s.v
theorem norm_encoded : mass s.encoded = 1 := (act_norm s.dec.unit _).trans s.gs.1

def state := Box.mean s.encoded

theorem state_iso : Isotropic s.state :=
  Box.iso (s.dec.ground_singlet s.gs (volume_even s.even) (square_connected s.even)
    s.ht s.hu (squareMatching s.even))

abbrev Ω := Config (Mode s.sites) × s.sites
def translated : Law s.Ω := (born s.v s.gs.1).prod (Law.uniform s.sites)

def place {b : ℕ} (x : s.sites) (i : Site b) : s.sites := x + s.win b i
def factor (b : ℕ) (i : Site b) := stagger (liftSite b i)
def raw (b : ℕ) (z : s.Ω) (i : Site b) : ℝ := factor b i * zSite z.1 (s.place z.2 i)
def aux (b : ℕ) (z : s.Ω) (i : Site b) : ℝ := factor b i * bitZ z.1 (s.place z.2 i)

def loss := (born s.v s.gs.1).E (fun σ => Window.avg (defect σ))

theorem loss_nn : 0 ≤ s.loss := by
  have he (σ : Config (Mode s.sites)) : 0 ≤ Window.avg (defect σ) := by
    rw [← (Law.uniform s.sites).const 0]
    exact (Law.uniform _).mon (defect_nn σ)
  exact ((born s.v s.gs.1).const 0).symm.trans_le ((born s.v s.gs.1).mon he)

theorem block_sign (b : ℕ) (σ : Config (Mode s.sites)) (x : s.sites) :
    Window.block (zSign s.G σ) (s.win b) x =
      Torus.sign x * zLinear (s.place (b:=b) x) (factor b) σ := by
  rw [Window.block,zLinear,Window.avg,Window.avg,← Law.mul]
  refine congrArg _ (funext fun i => ?_)
  change Torus.sign (x + project _ (liftSite b i)) * _ = _
  rw [Torus.sign_add s.even,Torus.sign_project s.even,mul_assoc]
  rfl

theorem raw_window (b k : ℕ) : s.W b k = Window.whole s.translated (s.raw b) k := by
  rw [W,Window.localMean,Window.whole,translated,Law.prod_eval]
  change _ = (born s.v s.gs.1).E (fun σ => Window.avg fun x => Window.avg (s.raw b (σ,x)) ^ k)
  rw [avg_switch,avg_switch]
  apply congrArg Window.avg
  funext x
  simp only [s.block_sign]
  exact s.spin.sign_linear s.gs.1 (s.place x) (factor b) (Torus.sign_sq x) k

theorem defect_average (b : ℕ) :
    s.translated.E (fun z => Window.avg (fun i : Site b => defect z.1 (s.place z.2 i))) =
      s.loss := by
  rw [translated,Law.prod_eval,loss]
  refine congrArg _ (funext fun σ => ?_)
  exact Window.translated (defect σ) (s.win b)

theorem distance (b k : ℕ) :
    |Window.whole s.translated (s.aux b) k - s.W b k| ≤ (k:ℝ) * s.loss := by
  rw [s.raw_window,← s.defect_average b]
  apply Window.reset
  · intro z i
    simp only [aux,factor,abs_mul,stagger_abs,one_mul,bitZ_abs]
    norm_num
  · intro z i
    rw [raw,factor,abs_mul,stagger_abs,one_mul]
    exact (zSite_bound ..).trans (by norm_num)
  intro z i
  rw [aux,raw,← mul_sub,abs_mul,factor,stagger_abs,one_mul,defect_distance]
  exact half_le_self (defect_nn _ _)

end Sample
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

namespace Sample
open XY.Square
variable (s : Sample)

theorem diagonal (F : Finset Cell)
    (hf : Function.Injective (project s.L ∘ inPatch F)) (g : Config F → ℝ) :
    ZWindow.read s.state F g = Window.avg fun x : s.sites =>
      (born s.v s.gs.1).E (fun σ => g (fun i => σ (x + project s.L i.val,true))) := by
  rw [state,Box.diag s.norm_encoded _ hf]
  refine congrArg Window.avg (funext fun x => ?_)
  exact s.dec.expect s.v s.gs.1 (fun σ => g (fun i => σ (x + project s.L i.val)))

theorem square_avg (b : ℕ) (f : Cell → ℝ) :
    (∑ i : square b, f i.val) / (square b).card = Window.avg fun i : Site b => f (liftSite b i) := by
  rw [Finset.sum_coe_sort,square_eq,Finset.sum_map,Finset.card_map,Finset.card_univ,Window.avg_eq]

theorem aux_value (b : ℕ) (σ : Config (Mode s.sites)) (x : s.sites) :
    ZWindow.V (square b) (fun i => σ (x + project s.L i.val,true)) =
      Window.avg (s.aux b (σ,x)) :=
  square_avg b (fun i => stagger i * bitZ σ (x + project s.L i))

theorem aux_moment (b k : ℕ) (hf : Function.Injective (project s.L ∘ inPatch (square b))) :
    ZWindow.moment s.state (square b) k = Window.whole s.translated (s.aux b) k := by
  rw [ZWindow.moment,s.diagonal _ hf,Window.whole,translated,Law.prod_eval]
  simp only [s.aux_value]
  exact (avg_switch (born s.v s.gs.1) (fun σ x => Window.avg (s.aux b (σ,x)) ^ k)).symm

theorem window_gap (b k : ℕ) (hf : Function.Injective (project s.L ∘ inPatch (square b))) :
    |ZWindow.moment s.state (square b) k - s.W b k| ≤ (k:ℝ) * s.loss := by
  rw [s.aux_moment b k hf]
  exact s.distance b k

end Sample

def DefectsVanish : Prop :=
  ∀ s : ℕ → Sample, Strong s → Tendsto (fun n => (s n).loss) atTop (𝓝 0)

def MinimumLimit : Prop :=
  ∀ s : ℕ → Sample, Strong s → ∀ ω, Tendsto (fun n => (s n).state) atTop (𝓝 ω) → HeisMin ω

theorem Strong.state_subseq {s : ℕ → Sample} (hs : Strong s) :
    ∃ (f : ℕ → ℕ) (ω : State), Tendsto f atTop atTop ∧ TI ω ∧ Isotropic ω ∧
      Tendsto (fun n => (s (f n)).state) atTop (𝓝 ω) := by
  obtain ⟨ω,_,f,hf,ht⟩ := bounded_compact.tendsto_subseq
    (x:=fun n => (s n).state) (fun n => Box.bound (s n).norm_encoded)
  refine ⟨f,ω,hf.tendsto_atTop,?_,Box.iso_limit ht (fun i => (s _).state_iso),ht⟩
  exact Box.limit (hs.comp hf.tendsto_atTop).volume (ψ:=fun n => (s (f n)).encoded)
    (fun n => (s _).norm_encoded) ht

theorem Strong.windows {s : ℕ → Sample} (hs : Strong s) (h : DefectsVanish)
    {ω : State} (ht : Tendsto (fun n => (s n).state) atTop (𝓝 ω)) (b k : ℕ) :
    Tendsto (fun n => (s n).W b k) atTop (𝓝 (ZWindow.moment ω (XY.Square.square b) k)) := by
  have hw := ((ZWindow.continuous_moment (XY.Square.square b) k).continuousAt.tendsto.comp ht)
  have he : Tendsto (fun n => (k:ℝ) * (s n).loss) atTop (𝓝 0) := by
    simpa using (h s hs).const_mul (k:ℝ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/2 := by positivity
  filter_upwards [hs.volume.eventually (project_eventually_injective (inPatch (XY.Square.square b))),
    Metric.tendsto_nhds.mp hw _ hp,he.eventually (gt_mem_nhds hp)] with n hn hx hh
  have hh' := ((s n).window_gap b k hn).trans_lt hh
  rw [← Real.dist_eq,dist_comm] at hh'
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hh' hx).trans_eq (add_halves _))

theorem local_of_minimum (hd : DefectsVanish) (hm : MinimumLimit) : LocalLimit := by
  intro s hs
  obtain ⟨f,ω,hf,_,hi,ht⟩ := hs.state_subseq
  exact ⟨f,ω,hf,hm _ (hs.comp hf) ω ht,hi,(hs.comp hf).windows hd ht⟩

end Hubbard
