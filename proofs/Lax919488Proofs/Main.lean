import Lax919488.RefinementBounds
import Mathlib.Tactic

namespace Lax919488Proofs

open Lax919488.FacePairings Lax919488.StackedPillows Lax919488.RefinementBounds
open Lax919488.PillowSubdivision Lax919488.RefinementSize Lax919488.RefinedDual
open Lax919488.MultigraphTwinWidth

/--
---
conclusion: Lax919488.RefinementBounds.bounded_twin_width_refinement
---
Use the stacked pillow refinement, transport the realization homeomorphism
to the given manifold, and apply the simplex count and dual-width bound.
-/
theorem bounded_twin_width_refinement {d n m : ℕ} (T : Diagram d (Fin n) (Fin m))
    {M : Type} [TopologicalSpace M] (h : T.IsPairing) (realizes : Nonempty (T.Realization ≃ₜ M)) :
    let s := depth d n
    let U := refine T s
    let N := Fintype.card (Cell (Fin n) (Fin m) s)
    U.IsPairing ∧ U.Refines T ∧ Nonempty (U.Realization ≃ₜ M) ∧
      N ≤ n + (d+1)*n*layers n ∧
      (1 ≤ d → 2 ≤ n → (N : ℝ) ≤ 7 * d * n * Real.logb 2 n) ∧ WidthAtMost U 4 := by
  have hd : 0 < d ∨ depth d n = 0 := by
    by_cases hd : d = 0
    · exact .inr (by simp [depth,hd])
    · exact .inl (Nat.pos_of_ne_zero hd)
  obtain ⟨paired,sub⟩ := pillow_refinement T (depth d n) hd h
  obtain ⟨eq,bound⟩ := size_bound T (depth d n) h
  have le : depth d n ≤ layers n := by unfold depth; split <;> omega
  have count := eq.le.trans (bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _))
  exact ⟨paired,sub,⟨sub.choose.trans realizes.some⟩,count,
    fun hd hn => (Nat.cast_le.mpr count).trans (logarithmic_bound d n hd hn),
    lift_sequence _ (dual_width T h)⟩

/--
---
conclusion: Lax919488.RefinementBounds.two_d_refinement
---
Use the shorter stacks, their size estimate, and the lifted width-4 sequence.
-/
theorem two_d_refinement {d n m : ℕ} (T : Diagram d (Fin n) (Fin m))
    {M : Type} [TopologicalSpace M] (hd : 1 ≤ d) (hn : 2 ≤ n)
    (h : T.IsPairing) (realizes : Nonempty (T.Realization ≃ₜ M)) :
    let s := shortLayers d n
    let U := refine T s
    U.IsPairing ∧ U.Refines T ∧ Nonempty (U.Realization ≃ₜ M) ∧
      (Fintype.card (Cell (Fin n) (Fin m) s) : ℝ) ≤ 2 * d * n * Real.logb 2 n ∧ WidthAtMost U 4 := by
  obtain ⟨paired,sub⟩ := pillow_refinement T (shortLayers d n) (.inl hd) h
  exact ⟨paired,sub,⟨sub.choose.trans realizes.some⟩,short_size T hd hn h,
    lift_sequence _ (short_dual_width T h)⟩

end Lax919488Proofs
