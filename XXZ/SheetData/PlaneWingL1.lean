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

def L1p0 := inlet1
theorem tapeL1p0 : Tape true true (dropEdge true (dropEdge true (dropEdge true (dropEdge true (leftPart table true 3)))))
    (dropEdge true (dropEdge true (dropEdge true (dropEdge true (leftPart table true 3))))) rho1 L1p0 :=
  Tape.zero enter1

def L1p1 := quartet 32 0 5 L1p0
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (initial 2))
theorem tapeL1p1 : Tape true true (dropEdge true (dropEdge true (dropEdge true (leftPart table true 3))))
    (dropEdge true (dropEdge true (dropEdge true (leftPart table true 3)))) rho1 L1p1 :=
  Tape.advance (g := 5) tapeL1p0 tag1 tag1 (by decide) (by decide) (by decide +kernel)

def L1p2 := quartet 32 1 7 L1p1
  (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (initial 2))
theorem tapeL1p2 : Tape true true (dropEdge true (dropEdge true (leftPart table true 3)))
    (dropEdge true (dropEdge true (leftPart table true 3))) rho1 L1p2 :=
  Tape.advance (g := 7) tapeL1p1 tag0 tag0 (by decide) (by decide) (by decide +kernel)

def L1p3 := quartet 32 2 9 L1p2
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (initial 2))
theorem tapeL1p3 : Tape true true (dropEdge true (leftPart table true 3))
    (dropEdge true (leftPart table true 3)) rho1 L1p3 :=
  Tape.advance (g := 9) tapeL1p2 tag1 tag1 (by decide) (by decide) (by decide +kernel)

end SquareBand.Input.Plane
