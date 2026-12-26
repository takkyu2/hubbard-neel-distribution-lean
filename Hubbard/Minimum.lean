module

public import Hubbard.Embedding

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

open Electron.Exchange

private theorem merge {r g e b ℓ v : ℝ} (hv : 0 < v)
    (h : (1-32*r) * (v*(2-4*b)) ≤ g + 4 * (524288 * v) * r)
    (hh : |g/v - (2-4*e)| ≤ 2048 * ℓ) :
    (1-32*r)*(2-4*b) ≤ 2-4*e + 2048*ℓ + 2097152*r := by
  have ht : g ≤ (2048*ℓ + (2-4*e)) * v :=
    (div_le_iff₀ hv).mp (sub_le_iff_le_add.mp (abs_le.mp hh).2)
  apply le_of_mul_le_mul_right _ hv
  linarith only [h,ht]

theorem Sample.compare (s : Sample) (hr : s.rate ≤ 1/64) :
    (1 - 32*s.rate) * (2 - 4*Torus.heisMinimum s.L) ≤
      2 - 4*heisEnergy s.state + 2048*Real.sqrt s.loss + 2097152*s.rate := by
  obtain ⟨φ,hn,hs,hg⟩ := trial s.even s.o
  have h := variational s.even s.o s.gs s.ht s.hu hr hn hs
  rw [hg] at h
  exact merge (XY.volume_pos _) h s.spin_estimate

theorem minimum_limit : MinimumLimit := by
  intro s hs ω ht
  have hTI := Box.limit hs.volume (ψ:=fun n => (s n).encoded)
    (fun n => (s n).norm_encoded) ht
  have ha := Torus.heis_limit hs.volume (fun n => (s n).even)
  have hb := continuous_heis.continuousAt.tendsto.comp ht
  have hd := (defects_vanish s hs).sqrt
  have hr := hs.ratio
  have hl := ((tendsto_const_nhds (x:=(1:ℝ))).sub (hr.const_mul 32)).mul
    ((tendsto_const_nhds (x:=(2:ℝ))).sub (ha.const_mul 4))
  have hu := (((tendsto_const_nhds (x:=(2:ℝ))).sub (hb.const_mul 4)).add
    (hd.const_mul 2048)).add (hr.const_mul 2097152)
  have he := le_of_tendsto_of_tendsto hl hu
    ((hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))).mono
      fun n hn => (s n).compare hn.le)
  obtain ⟨η,hη⟩ := heis_exists
  have hh := (min_iff_energy.mp hη).2
  apply min_iff_energy.mpr
  exact ⟨hTI, le_antisymm (by norm_num at he; linarith only [he]) (hh ▸ hη.2 _ hTI)⟩

theorem local_limit : LocalLimit := local_from_energy minimum_limit

end Hubbard
