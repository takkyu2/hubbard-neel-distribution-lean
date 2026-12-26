module

public import XXZ.FilmReading
public import XXZ.SheetData.PlaneLabels

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Plane

open SquareBand.Film SquareBand.Strip.Transfer

def Av000 := closedStep 32 true inlet0 raw0 (toggle 0 0 (toggle 0 1 (initial 2)))
theorem readAv000 : Reading true 1 (send (table false) (hit 0 0 (hit 0 1 (table false))) rho0) Av000 :=
  go_in tag0 ((tag0.hit 0 1).hit 0 0) enter0 (by decide) (by decide +kernel)

theorem sumv000 : price 32 Av000 exitRows = 234225498724023409760055524955064592565974568271872 := by decide +kernel

theorem bondv000 :
    (6260296470/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 1) 0 0 * dot 0 1 0) := by
  rw [across_trace _ (table_ok.prior false).2]
  exact Reading.bound readAv000 exitOk.read (by decide) (by decide) (by decide) sumv000 (by norm_num)

def Ah000 := closedStep 32 true inlet0 raw0 (toggle 0 0 (initial 2))
theorem readAh000 : Reading true 1 (send (table false) (hit 0 0 (table false)) rho0) Ah000 :=
  go_in tag0 (tag0.hit 0 0) enter0 (by decide) (by decide +kernel)

def Bh000 := closedStep 32 false exitRows raw1 (toggle 0 0 (initial 2))
theorem readBh000 : Reading false 1 (receive (table true) (hit 0 0 (table true)) 1) Bh000 :=
  go_out tag1 (tag1.hit 0 0) exitOk (by decide) (by decide +kernel)

theorem sumh000 : price 32 Ah000 Bh000 = 234615387031077382966495781670068558325751915140914 := by decide +kernel

theorem bondh000 :
    (6270717268/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 0 0 * dot 1 0 0) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh000 readBh000 (by decide) (by decide) (by decide) sumh000 (by norm_num)

def Ah001 := closedStep 32 true inlet0 raw0 (toggle 0 1 (initial 2))
theorem readAh001 : Reading true 1 (send (table false) (hit 0 1 (table false)) rho0) Ah001 :=
  go_in tag0 (tag0.hit 0 1) enter0 (by decide) (by decide +kernel)

def Bh001 := closedStep 32 false exitRows raw1 (toggle 0 1 (initial 2))
theorem readBh001 : Reading false 1 (receive (table true) (hit 0 1 (table true)) 1) Bh001 :=
  go_out tag1 (tag1.hit 0 1) exitOk (by decide) (by decide +kernel)

theorem sumh001 : price 32 Ah001 Bh001 = 234548602583120496754519146786882183319970381343600 := by decide +kernel

theorem bondh001 :
    (6268932276/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 1 0 * dot 1 1 0) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh001 readBh001 (by decide) (by decide) (by decide) sumh001 (by norm_num)

def Av010 := closedStep 32 true inlet0 raw0 (toggle 1 0 (toggle 1 1 (initial 2)))
theorem readAv010 : Reading true 1 (send (table false) (hit 1 0 (hit 1 1 (table false))) rho0) Av010 :=
  go_in tag0 ((tag0.hit 1 1).hit 1 0) enter0 (by decide) (by decide +kernel)

theorem sumv010 : price 32 Av010 exitRows = 132705526572641746066887798134476764466271378997248 := by decide +kernel

theorem bondv010 :
    (3546906481/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 1) 0 1 * dot 0 1 1) := by
  rw [across_trace _ (table_ok.prior false).2]
  exact Reading.bound readAv010 exitOk.read (by decide) (by decide) (by decide) sumv010 (by norm_num)

def Ah010 := closedStep 32 true inlet0 raw0 (toggle 1 0 (initial 2))
theorem readAh010 : Reading true 1 (send (table false) (hit 1 0 (table false)) rho0) Ah010 :=
  go_in tag0 (tag0.hit 1 0) enter0 (by decide) (by decide +kernel)

def Bh010 := closedStep 32 false exitRows raw1 (toggle 1 0 (initial 2))
theorem readBh010 : Reading false 1 (receive (table true) (hit 1 0 (table true)) 1) Bh010 :=
  go_out tag1 (tag1.hit 1 0) exitOk (by decide) (by decide +kernel)

theorem sumh010 : price 32 Ah010 Bh010 = 133244726000733080024761264751846157700838789045380 := by decide +kernel

theorem bondh010 :
    (3561318013/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 0 1 * dot 1 0 1) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh010 readBh010 (by decide) (by decide) (by decide) sumh010 (by norm_num)

def Ah011 := closedStep 32 true inlet0 raw0 (toggle 1 1 (initial 2))
theorem readAh011 : Reading true 1 (send (table false) (hit 1 1 (table false)) rho0) Ah011 :=
  go_in tag0 (tag0.hit 1 1) enter0 (by decide) (by decide +kernel)

def Bh011 := closedStep 32 false exitRows raw1 (toggle 1 1 (initial 2))
theorem readBh011 : Reading false 1 (receive (table true) (hit 1 1 (table true)) 1) Bh011 :=
  go_out tag1 (tag1.hit 1 1) exitOk (by decide) (by decide +kernel)

theorem sumh011 : price 32 Ah011 Bh011 = 133247499076326762848982373129019194741695357947736 := by decide +kernel

theorem bondh011 :
    (3561392131/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 1 1 * dot 1 1 1) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh011 readBh011 (by decide) (by decide) (by decide) sumh011 (by norm_num)

def Av020 := closedStep 32 true inlet0 raw0 (toggle 2 0 (toggle 2 1 (initial 2)))
theorem readAv020 : Reading true 1 (send (table false) (hit 2 0 (hit 2 1 (table false))) rho0) Av020 :=
  go_in tag0 ((tag0.hit 2 1).hit 2 0) enter0 (by decide) (by decide +kernel)

theorem sumv020 : price 32 Av020 exitRows = 132673295484334841038396611419562436061782593241088 := by decide +kernel

theorem bondv020 :
    (3546045020/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 1) 0 2 * dot 0 1 2) := by
  rw [across_trace _ (table_ok.prior false).2]
  exact Reading.bound readAv020 exitOk.read (by decide) (by decide) (by decide) sumv020 (by norm_num)

def Ah020 := closedStep 32 true inlet0 raw0 (toggle 2 0 (initial 2))
theorem readAh020 : Reading true 1 (send (table false) (hit 2 0 (table false)) rho0) Ah020 :=
  go_in tag0 (tag0.hit 2 0) enter0 (by decide) (by decide +kernel)

def Bh020 := closedStep 32 false exitRows raw1 (toggle 2 0 (initial 2))
theorem readBh020 : Reading false 1 (receive (table true) (hit 2 0 (table true)) 1) Bh020 :=
  go_out tag1 (tag1.hit 2 0) exitOk (by decide) (by decide +kernel)

theorem sumh020 : price 32 Ah020 Bh020 = 133212554432294024336459654520391454031942120653357 := by decide +kernel

theorem bondh020 :
    (3560458143/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 0 2 * dot 1 0 2) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh020 readBh020 (by decide) (by decide) (by decide) sumh020 (by norm_num)

def Ah021 := closedStep 32 true inlet0 raw0 (toggle 2 1 (initial 2))
theorem readAh021 : Reading true 1 (send (table false) (hit 2 1 (table false)) rho0) Ah021 :=
  go_in tag0 (tag0.hit 2 1) enter0 (by decide) (by decide +kernel)

def Bh021 := closedStep 32 false exitRows raw1 (toggle 2 1 (initial 2))
theorem readBh021 : Reading false 1 (receive (table true) (hit 2 1 (table true)) 1) Bh021 :=
  go_out tag1 (tag1.hit 2 1) exitOk (by decide) (by decide +kernel)

theorem sumh021 : price 32 Ah021 Bh021 = 133215350550835127783272408163060665230026559795514 := by decide +kernel

theorem bondh021 :
    (3560532876/10^10) ≤ raw table (fun b => diagonal (probIn b)) false (dot (0 : Fin 2) 1 2 * dot 1 1 2) := by
  rw [along_trace _ (table_ok.prior false).2]
  exact Reading.bound readAh021 readBh021 (by decide) (by decide) (by decide) sumh021 (by norm_num)

end SquareBand.Input.Plane
