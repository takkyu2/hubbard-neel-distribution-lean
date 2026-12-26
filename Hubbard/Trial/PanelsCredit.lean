module

public import Hubbard.Trial.PanelsBound
public import Hubbard.Trial.PanelsReceipt0

@[expose] public section
noncomputable section

namespace XY.Square.Dots.Atlas.Singlet

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

-- XXZ.Atlas.Credit
theorem balanced : Verified (closed ∘ signed) 0 pageCount :=
  (@Verified.join (closed ∘ signed) 0 160 153
  (@Verified.join (closed ∘ signed) 0 80 80
  (@Verified.join (closed ∘ signed) 0 40 40
  (@Verified.join (closed ∘ signed) 0 16 24
  (@Verified.join (closed ∘ signed) 0 8 8
  balancedBlock0
  balancedBlock8)
  (@Verified.join (closed ∘ signed) 16 8 16
  balancedBlock16
  (@Verified.join (closed ∘ signed) 24 8 8
  balancedBlock24
  balancedBlock32)))
  (@Verified.join (closed ∘ signed) 40 16 24
  (@Verified.join (closed ∘ signed) 40 8 8
  balancedBlock40
  balancedBlock48)
  (@Verified.join (closed ∘ signed) 56 8 16
  balancedBlock56
  (@Verified.join (closed ∘ signed) 64 8 8
  balancedBlock64
  balancedBlock72))))
  (@Verified.join (closed ∘ signed) 80 40 40
  (@Verified.join (closed ∘ signed) 80 16 24
  (@Verified.join (closed ∘ signed) 80 8 8
  balancedBlock80
  balancedBlock88)
  (@Verified.join (closed ∘ signed) 96 8 16
  balancedBlock96
  (@Verified.join (closed ∘ signed) 104 8 8
  balancedBlock104
  balancedBlock112)))
  (@Verified.join (closed ∘ signed) 120 16 24
  (@Verified.join (closed ∘ signed) 120 8 8
  balancedBlock120
  balancedBlock128)
  (@Verified.join (closed ∘ signed) 136 8 16
  balancedBlock136
  (@Verified.join (closed ∘ signed) 144 8 8
  balancedBlock144
  balancedBlock152)))))
  (@Verified.join (closed ∘ signed) 160 80 73
  (@Verified.join (closed ∘ signed) 160 40 40
  (@Verified.join (closed ∘ signed) 160 16 24
  (@Verified.join (closed ∘ signed) 160 8 8
  balancedBlock160
  balancedBlock168)
  (@Verified.join (closed ∘ signed) 176 8 16
  balancedBlock176
  (@Verified.join (closed ∘ signed) 184 8 8
  balancedBlock184
  balancedBlock192)))
  (@Verified.join (closed ∘ signed) 200 16 24
  (@Verified.join (closed ∘ signed) 200 8 8
  balancedBlock200
  balancedBlock208)
  (@Verified.join (closed ∘ signed) 216 8 16
  balancedBlock216
  (@Verified.join (closed ∘ signed) 224 8 8
  balancedBlock224
  balancedBlock232))))
  (@Verified.join (closed ∘ signed) 240 40 33
  (@Verified.join (closed ∘ signed) 240 16 24
  (@Verified.join (closed ∘ signed) 240 8 8
  balancedBlock240
  balancedBlock248)
  (@Verified.join (closed ∘ signed) 256 8 16
  balancedBlock256
  (@Verified.join (closed ∘ signed) 264 8 8
  balancedBlock264
  balancedBlock272)))
  (@Verified.join (closed ∘ signed) 280 16 17
  (@Verified.join (closed ∘ signed) 280 8 8
  balancedBlock280
  balancedBlock288)
  (@Verified.join (closed ∘ signed) 296 8 9
  balancedBlock296
  (@Verified.join (closed ∘ signed) 304 8 1
  balancedBlock304
  balancedBlock312))))))

open Bands.Spins

theorem credit :
    ∀ᶠ w in large, w.Iso → (-108361959538876853329575542784:ℝ) + 4*83103305103326772237642498048*target w - 6102002269771995455422464 ≤
      16777216 * ((Bands.Spins.scale:ℝ) * margin Bands.Ledger.Singlet.terms
        (Bands.Ledger.unroll Bands.Ledger.Singlet.result.1) (profile w)) := by
  have h := spatial_test (n:=pageCount) (t:=16777216) (c:=constantTerm) (e:=energy)
    (by decide +kernel) empty_code first_code margin_ok revenue_ok all_costs balanced
  rw [total_cost] at h
  simp only [energy,constantTerm,Int.cast_neg,Int.cast_ofNat,Nat.cast_ofNat] at h
  exact h

end XY.Square.Dots.Atlas.Singlet
