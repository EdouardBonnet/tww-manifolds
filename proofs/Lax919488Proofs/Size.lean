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

/-- Integer powers certify the few lower bounds on logarithms needed close
to a change in the ceiling logarithm. -/
private theorem lower_log (p q a n : ℕ) (h : 2^p ≤ a^q) (ha : a ≤ n) :
    (p : ℝ) ≤ q * Real.logb 2 n := by
  have power : (2 : ℝ)^p ≤ (n : ℝ)^q := by exact_mod_cast h.trans (Nat.pow_le_pow_left ha _)
  have log := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) power
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] using log

private theorem per_simplex {d n : ℕ} (hd : 2 ≤ d) (hn : 6 ≤ n) (except : ¬(d=2 ∧ n=9)) :
    1 + ((d:ℝ)+1)*(Nat.clog 2 n : ℝ) ≤ 2*d*Real.logb 2 n := by
  let k := Nat.clog 2 n
  let L := Real.logb 2 n
  change 1 + ((d:ℝ)+1)*(k:ℝ) ≤ 2*d*L
  have D : (2:ℝ) ≤ d := by exact_mod_cast hd
  have estimate (K : ℕ) (b : ℝ) (hK : k ≤ K) (coeff : 1+((d:ℝ)+1)*K ≤ 2*d*b)
      (hb : b ≤ L) : 1+((d:ℝ)+1)*k ≤ 2*d*L := calc
    _ ≤ 1+((d:ℝ)+1)*K := by gcongr
    _ ≤ _ := coeff
    _ ≤ _ := by gcongr
  by_cases high : 5 ≤ k
  · have K : (5:ℝ) ≤ k := by exact_mod_cast high
    have hle : k ≤ Nat.log 2 n + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
    have realle : (k:ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hle
    have logle : (Nat.log 2 n : ℝ) ≤ L := by exact_mod_cast Real.natLog_le_logb n 2
    apply estimate k (k-1) le_rfl
    · nlinarith only [mul_nonneg (sub_nonneg.mpr D) (sub_nonneg.mpr K),D,K]
    · linarith
  by_cases eight : n ≤ 8
  · apply estimate 3 (5/2) (Nat.clog_le_of_le_pow (by simpa using eight))
    · push_cast; linarith
    · have := lower_log 5 2 6 n (by decide) hn
      dsimp [L]; norm_num at this; linarith
  by_cases nine : n=9
  · have three : (3:ℝ) ≤ d := by exact_mod_cast (show 3≤d by omega)
    apply estimate 4 3 (by omega)
    · push_cast; linarith
    · have := lower_log 3 1 8 n (by decide) (by omega)
      simpa [L] using this
  · apply estimate 4 (13/4) (by omega)
    · push_cast; linarith
    · have := lower_log 13 4 10 n (by decide) (by omega)
      dsimp [L]; norm_num at this; linarith

/--
---
conclusion: Lax919488.RefinementSize.short_size
---
For large stacks the inequality follows from the ceiling logarithm being
at most one above the floor logarithm. At the first few levels use integer
power comparisons. At $d=2$, $n=9$ the facet count gives at most 13 gluings.
-/
theorem short_size {d n m : ℕ} (T : Diagram d (Fin n) (Fin m)) (hd : 1 ≤ d) (hn : 2 ≤ n)
    (h : T.IsPairing) :
    (Fintype.card (Cell (Fin n) (Fin m) (shortLayers d n)) : ℝ) ≤ 2*d*n*Real.logb 2 n := by
  obtain ⟨eq,bd⟩ := Lax919488.RefinementSize.size_bound T (shortLayers d n) h
  rw [eq]
  by_cases flat : d ≤ 1 ∨ n ≤ 5
  · rw [shortLayers,if_pos flat]
    simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    have L : (1:ℝ) ≤ Real.logb 2 n := by simpa using lower_log 1 1 2 n (by decide) hn
    have D : (1:ℝ) ≤ d := by exact_mod_cast hd
    calc
      (n:ℝ) = 1 * 1 * n * 1 := by ring
      _ ≤ 2 * d * n * Real.logb 2 n := by gcongr; norm_num
  · rw [shortLayers,if_neg flat] at bd ⊢
    by_cases special : d=2 ∧ n=9
    · obtain ⟨rfl,rfl⟩ := special
      have facets := (Lax919488.RefinementSize.size_bound T 1 h).2
      have M : m ≤ 13 := by omega
      have k : Nat.clog 2 9 = 4 := by decide
      have b : 9+2*Nat.clog 2 9*m ≤ 113 := by rw [k]; omega
      have l := lower_log 19 6 9 9 (by decide) le_rfl
      calc
        _ ≤ (113:ℝ) := by exact_mod_cast b
        _ ≤ _ := by norm_num at l ⊢; linarith
    · have coeff := per_simplex (d := d) (n := n) (by omega) (by omega) special
      calc
        _ ≤ ((n+(d+1)*n*Nat.clog 2 n : ℕ) : ℝ) := by exact_mod_cast bd
        _ = (n:ℝ) * (1+((d:ℝ)+1)*(Nat.clog 2 n : ℝ)) := by push_cast; ring
        _ ≤ n * (2*d*Real.logb 2 n) := by gcongr
        _ = _ := by ring

end Lax919488Proofs.Size
