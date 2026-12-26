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

def R3p0 := exitRows
theorem tapeR3p0 : Tape false true (dropEdge false (dropEdge false (dropEdge false (rightPart table false 3))))
    (dropEdge false (dropEdge false (dropEdge false (rightPart table false 3)))) 1 R3p0 :=
  Tape.zero exitOk

def R3p1 := quartet 32 0 5 R3p0
  (openLetters 32 false true raw0 (initial 2)) (openLetters 32 false true raw0 (initial 2))
theorem tapeR3p1 : Tape false true (dropEdge false (dropEdge false (rightPart table false 3)))
    (dropEdge false (dropEdge false (rightPart table false 3))) 1 R3p1 :=
  Tape.advance (g := 5) tapeR3p0 tag0 tag0 (by decide) (by decide) (by decide +kernel)

def R3p2 := quartet 32 1 7 R3p1
  (openLetters 32 false true raw1 (initial 2)) (openLetters 32 false true raw1 (initial 2))
theorem tapeR3p2 : Tape false true (dropEdge false (rightPart table false 3))
    (dropEdge false (rightPart table false 3)) 1 R3p2 :=
  Tape.advance (g := 7) tapeR3p1 tag1 tag1 (by decide) (by decide) (by decide +kernel)

def R3p3 := quartet 32 2 9 R3p2
  (openLetters 32 false true raw0 (initial 2)) (openLetters 32 false true raw0 (initial 2))
theorem tapeR3p3 : Tape false true (rightPart table false 3)
    (rightPart table false 3) 1 R3p3 :=
  Tape.advance (g := 9) tapeR3p2 tag0 tag0 (by decide) (by decide) (by decide +kernel)

end SquareBand.Input.Plane
