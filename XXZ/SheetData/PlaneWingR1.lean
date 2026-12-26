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

def R1p0 := exitRows
theorem tapeR1p0 : Tape false true (dropEdge false (dropEdge false (dropEdge false (rightPart table true 3))))
    (dropEdge false (dropEdge false (dropEdge false (rightPart table true 3)))) 1 R1p0 :=
  Tape.zero exitOk

def R1p1 := quartet 32 0 5 R1p0
  (openLetters 32 false true raw1 (initial 2)) (openLetters 32 false true raw1 (initial 2))
theorem tapeR1p1 : Tape false true (dropEdge false (dropEdge false (rightPart table true 3)))
    (dropEdge false (dropEdge false (rightPart table true 3))) 1 R1p1 :=
  Tape.advance (g := 5) tapeR1p0 tag1 tag1 (by decide) (by decide) (by decide +kernel)

def R1p2 := quartet 32 1 7 R1p1
  (openLetters 32 false true raw0 (initial 2)) (openLetters 32 false true raw0 (initial 2))
theorem tapeR1p2 : Tape false true (dropEdge false (rightPart table true 3))
    (dropEdge false (rightPart table true 3)) 1 R1p2 :=
  Tape.advance (g := 7) tapeR1p1 tag0 tag0 (by decide) (by decide) (by decide +kernel)

def R1p3 := quartet 32 2 9 R1p2
  (openLetters 32 false true raw1 (initial 2)) (openLetters 32 false true raw1 (initial 2))
theorem tapeR1p3 : Tape false true (rightPart table true 3)
    (rightPart table true 3) 1 R1p3 :=
  Tape.advance (g := 9) tapeR1p2 tag1 tag1 (by decide) (by decide) (by decide +kernel)

end SquareBand.Input.Plane
