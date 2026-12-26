module

public import Hubbard.Final

@[expose] public section

/-- The full joint-limit statement with no hypotheses from the comparison theorem. -/
theorem HalfFilled.neel_distribution : HalfFilled.Target :=
  Hubbard.Interface.solution
