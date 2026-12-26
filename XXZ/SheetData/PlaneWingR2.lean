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

def R2p0 := exitRows
theorem tapeR2p0 : Tape false false (dropEdge false (dropEdge false (dropEdge false (rightPart table false 3))))
    (dropEdge false (dropEdge false (dropEdge false (rightPart table false 3)))) 1 R2p0 :=
  Tape.zero exitOk

def R2p1 := quartet 32 0 5 R2p0
  (openLetters 32 false false raw0 (initial 2)) (openLetters 32 false false raw0 (initial 2))
theorem tapeR2p1 : Tape false false (dropEdge false (dropEdge false (rightPart table false 3)))
    (dropEdge false (dropEdge false (rightPart table false 3))) 1 R2p1 :=
  Tape.advance (g := 5) tapeR2p0 tag0 tag0 (by decide) (by decide) (by decide +kernel)

def R2p2 := quartet 32 1 7 R2p1
  (openLetters 32 false false raw1 (initial 2)) (openLetters 32 false false raw1 (initial 2))
theorem tapeR2p2 : Tape false false (dropEdge false (rightPart table false 3))
    (dropEdge false (rightPart table false 3)) 1 R2p2 :=
  Tape.advance (g := 7) tapeR2p1 tag1 tag1 (by decide) (by decide) (by decide +kernel)

def R2p3 := quartet 32 2 9 R2p2
  (openLetters 32 false false raw0 (initial 2)) (openLetters 32 false false raw0 (initial 2))
theorem tapeR2p3 : Tape false false (rightPart table false 3)
    (rightPart table false 3) 1 R2p3 :=
  Tape.advance (g := 9) tapeR2p2 tag0 tag0 (by decide) (by decide) (by decide +kernel)

end SquareBand.Input.Plane
