module

public import XXZ.FilmSides
public import XXZ.SheetData.PlaneTable

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Plane

open SquareBand.Film

theorem tag0 : Labeled 32 raw0 (table false) (initial 2) :=
  labeled (by decide) (by decide +kernel) raw0_length (table_ok.capacity false)
def inlet0 := inlet 32 p0
theorem enter0 : Seed true rho0 inlet0 := seed_in level0

theorem tag1 : Labeled 32 raw1 (table true) (initial 2) :=
  labeled (by decide) (by decide +kernel) raw1_length (table_ok.capacity true)
def inlet1 := inlet 32 p1
theorem enter1 : Seed true rho1 inlet1 := seed_in level1

def exitRows := outlet 32
theorem exitOk : Seed false (1 : SquareBand.Bath.Mat (Fin 32)) exitRows := seed_out 32

end SquareBand.Input.Plane
