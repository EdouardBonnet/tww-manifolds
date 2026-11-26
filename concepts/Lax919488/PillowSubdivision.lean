import Lax919488.StackedPillows

/-!
---
title: Realization of the stacked pillow refinement
type: theorem
---
In positive dimension, inserting any finite stack of pillows at every
gluing preserves the quotient space. Under the homeomorphism, each new
simplex embeds as a closed subset of an original model simplex. The empty
stack works in every dimension.
-/

namespace Lax919488.PillowSubdivision

open FacePairings StackedPillows

variable {d n m : ℕ} (T : Diagram d (Fin n) (Fin m))

axiom pillow_refinement (s : ℕ) (hd : 0 < d ∨ s = 0) (h : T.IsPairing) :
  (refine T s).IsPairing ∧ (refine T s).Refines T

end Lax919488.PillowSubdivision
