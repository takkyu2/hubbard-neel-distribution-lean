module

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

open SquareBand.Film

def L3p0 := inlet0
theorem tapeL3p0 : Tape true true (dropEdge true (dropEdge true (dropEdge true (dropEdge true (leftPart table false 3)))))
    (dropEdge true (dropEdge true (dropEdge true (dropEdge true (leftPart table false 3))))) rho0 L3p0 :=
  Tape.zero enter0

def L3p1 := quartet 32 0 5 L3p0
  (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (initial 2))
theorem tapeL3p1 : Tape true true (dropEdge true (dropEdge true (dropEdge true (leftPart table false 3))))
    (dropEdge true (dropEdge true (dropEdge true (leftPart table false 3)))) rho0 L3p1 :=
  Tape.advance (g := 5) tapeL3p0 tag0 tag0 (by decide) (by decide) (by decide +kernel)

def L3p2 := quartet 32 1 7 L3p1
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (initial 2))
theorem tapeL3p2 : Tape true true (dropEdge true (dropEdge true (leftPart table false 3)))
    (dropEdge true (dropEdge true (leftPart table false 3))) rho0 L3p2 :=
  Tape.advance (g := 7) tapeL3p1 tag1 tag1 (by decide) (by decide) (by decide +kernel)

def L3p3 := quartet 32 2 9 L3p2
  (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (initial 2))
theorem tapeL3p3 : Tape true true (dropEdge true (leftPart table false 3))
    (dropEdge true (leftPart table false 3)) rho0 L3p3 :=
  Tape.advance (g := 9) tapeL3p2 tag0 tag0 (by decide) (by decide) (by decide +kernel)

end SquareBand.Input.Plane
