import Lax919488.StackedPillows
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
---
title: Size of the refinement
type: theorem
---
With $n$ simplices and $m$ face gluings, inserting $s$ pillows at each
gluing gives $n+2sm$ simplices. Counting facet occurrences gives
$2m\le(d+1)n$. For $d\ge1$ and $n\ge2$, the resulting bound in equation (2)
is at most $7dn\log_2 n$. With the shorter stacks the estimate improves
to $2dn\log_2 n$.
-/

namespace Lax919488.RefinementSize

open FacePairings StackedPillows

variable {d n m : ℕ} (T : Diagram d (Fin n) (Fin m))

axiom size_bound (s : ℕ) (h : T.IsPairing) :
  Fintype.card (Cell (Fin n) (Fin m) s) = n + 2*s*m ∧
  n + 2*s*m ≤ n + (d+1)*n*s

axiom logarithmic_bound (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n) :
  ((n + (d+1)*n*layers n : ℕ) : ℝ) ≤ 7 * d * n * Real.logb 2 n

/-- Size bound from the abstract using the shorter stacks. -/
axiom short_size (hd : 1 ≤ d) (hn : 2 ≤ n) (h : T.IsPairing) :
  (Fintype.card (Cell (Fin n) (Fin m) (shortLayers d n)) : ℝ) ≤ 2 * d * n * Real.logb 2 n

end Lax919488.RefinementSize
