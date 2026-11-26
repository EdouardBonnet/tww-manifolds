import Lax919488.RefinementSize
import Mathlib.Tactic

namespace Lax919488Proofs.Size

open Lax919488.FacePairings Lax919488.StackedPillows

/--
---
conclusion: Lax919488.RefinementSize.size_bound
---
Each gluing contributes $2s$ new simplices. Its two facet occurrences are
distinct from those of every other gluing, so $2m\le (d+1)n$.
-/
theorem size_bound {d n m : ℕ} (T : Diagram d (Fin n) (Fin m)) (s : ℕ) (h : T.IsPairing) :
    Fintype.card (Cell (Fin n) (Fin m) s) = n + 2*s*m ∧ n + 2*s*m ≤ n + (d+1)*n*s := by
  have bound := Fintype.card_le_of_injective _ h
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at bound
  constructor
  · simp [Cell,Nat.mul_comm]
  · exact Nat.add_le_add_left (by nlinarith only [Nat.mul_le_mul_right s bound]) n

/--
---
conclusion: Lax919488.RefinementSize.logarithmic_bound
---
For $n\ge2$, the ceiling logarithm is at most the floor logarithm plus $1$.
Thus the number of layers is at most $3\lfloor\log_2 n\rfloor$.
-/
theorem logarithmic_bound (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n) :
    ((n + (d+1)*n*layers n : ℕ) : ℝ) ≤ 7 * d * n * Real.logb 2 n := by
  have pos := Nat.log_pos (by decide : 1 < 2) hn
  have upper := Nat.clog_le_of_le_pow (b := 2) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have layer : layers n ≤ 3 * Nat.log 2 n := by unfold layers; omega
  have baseline : 1*n*1 ≤ d*n*Nat.log 2 n := by gcongr; omega
  have estimate : n + (d+1)*n*layers n ≤ 7*d*n*Nat.log 2 n := calc
    _ ≤ n + (2*d)*n*(3*Nat.log 2 n) := by gcongr; omega
    _ ≤ _ := by nlinarith only [baseline]
  calc
    _ ≤ ((7*d*n*Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast estimate
    _ ≤ _ := by
      push_cast
      gcongr
      exact_mod_cast Real.natLog_le_logb n 2

end Lax919488Proofs.Size
