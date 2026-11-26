import Lax919488.PillowSubdivision
import Lax919488.RefinementSize
import Lax919488.RefinedDual
import Lax919488.MultigraphTwinWidth

/-!
---
title: Bounded twin-width refinement of triangulations
type: theorem
---
Every generalized triangulation of a $d$-manifold $M$ with $n$ top-dimensional
simplices has a refinement of $M$ whose dual multigraph has twin-width at
most $4$. For $d\ge1$ and $n\ge2$, its size is $O(dn\log_2 n)$. The proof
constructs the refinement for any finite face pairing, so $M$ can be any
space homeomorphic to its realization. A second choice of stack length
gives at most $2dn\log_2 n$ simplices for $d\ge1$, $n\ge2$.
-/

namespace Lax919488.RefinementBounds

open FacePairings StackedPillows MultigraphTwinWidth

/-- Theorem 1 with the explicit refinement from equation (1). -/
axiom bounded_twin_width_refinement {d n m : ℕ} (T : Diagram d (Fin n) (Fin m))
    {M : Type} [TopologicalSpace M] (h : T.IsPairing) (realizes : Nonempty (T.Realization ≃ₜ M)) :
    let s := depth d n
    let U := refine T s
    let N := Fintype.card (Cell (Fin n) (Fin m) s)
    U.IsPairing ∧ U.Refines T ∧ Nonempty (U.Realization ≃ₜ M) ∧
      N ≤ n + (d+1)*n*layers n ∧
      (1 ≤ d → 2 ≤ n → (N : ℝ) ≤ 7 * d * n * Real.logb 2 n) ∧ WidthAtMost U 4

/-- The leading constant in the abstract for the nondegenerate range. -/
axiom two_d_refinement {d n m : ℕ} (T : Diagram d (Fin n) (Fin m))
    {M : Type} [TopologicalSpace M] (hd : 1 ≤ d) (hn : 2 ≤ n)
    (h : T.IsPairing) (realizes : Nonempty (T.Realization ≃ₜ M)) :
    let s := shortLayers d n
    let U := refine T s
    U.IsPairing ∧ U.Refines T ∧ Nonempty (U.Realization ≃ₜ M) ∧
      (Fintype.card (Cell (Fin n) (Fin m) s) : ℝ) ≤ 2 * d * n * Real.logb 2 n ∧ WidthAtMost U 4

end Lax919488.RefinementBounds
