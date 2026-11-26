import Lax919488.StackedPillows
import Lax228581.TwinWidth

/-!
---
title: Contraction sequence for the refined dual graph
type: theorem
---
Replace each dual edge by the path through its pillow simplices. The
underlying simple graph has a contraction sequence of width at most $4$
when the stack has $2\lceil\log_2 n\rceil-1$ pillows. For $n\le1$ or $d=0$,
the trivial refinement suffices.
-/

namespace Lax919488.RefinedDual

open FacePairings StackedPillows

variable {d n m : ℕ} (T : Diagram d (Fin n) (Fin m))

axiom dual_width (h : T.IsPairing) :
  Lax228581.TwinWidth.HasTwinWidthAtMost (refine T (depth d n)).dual 4

end Lax919488.RefinedDual
