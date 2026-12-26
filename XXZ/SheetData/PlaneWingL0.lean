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

def L0p0 := inlet1
theorem tapeL0p0 : Tape true false (dropEdge true (dropEdge true (dropEdge true (dropEdge true (leftPart table true 3)))))
    (dropEdge true (dropEdge true (dropEdge true (dropEdge true (leftPart table true 3))))) rho1 L0p0 :=
  Tape.zero enter1

def L0p1 := quartet 32 0 5 L0p0
  (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (initial 2))
theorem tapeL0p1 : Tape true false (dropEdge true (dropEdge true (dropEdge true (leftPart table true 3))))
    (dropEdge true (dropEdge true (dropEdge true (leftPart table true 3)))) rho1 L0p1 :=
  Tape.advance (g := 5) tapeL0p0 tag1 tag1 (by decide) (by decide) (by decide +kernel)

def L0p2 := quartet 32 1 7 L0p1
  (openLetters 32 true false raw0 (initial 2)) (openLetters 32 true false raw0 (initial 2))
theorem tapeL0p2 : Tape true false (dropEdge true (dropEdge true (leftPart table true 3)))
    (dropEdge true (dropEdge true (leftPart table true 3))) rho1 L0p2 :=
  Tape.advance (g := 7) tapeL0p1 tag0 tag0 (by decide) (by decide) (by decide +kernel)

def L0p3 := quartet 32 2 9 L0p2
  (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (initial 2))
theorem tapeL0p3 : Tape true false (dropEdge true (leftPart table true 3))
    (dropEdge true (leftPart table true 3)) rho1 L0p3 :=
  Tape.advance (g := 9) tapeL0p2 tag1 tag1 (by decide) (by decide) (by decide +kernel)

end SquareBand.Input.Plane
