import Lax919488.FacePairings
import Mathlib.Data.Nat.Log

/-!
---
title: Stacked pillow refinement
type: definition
---
Insert $s$ pillows at each face gluing. Each pillow consists of two
$d$-simplices paired along the $d$ facets containing vertex $0$. Their
opposite facets attach to their two neighbors. Seam $j$ is the gluing after
the first $j$ pillows. The two end seams use the frames of the old gluing.
With $s=0$ the construction recovers the original face pairings.
-/

namespace Lax919488.StackedPillows

open FacePairings

abbrev Cell (V E : Type) (s : ℕ) := V ⊕ (E × Fin (2*s))
abbrev Joint (d : ℕ) (E : Type) (s : ℕ) := E × (Fin (s+1) ⊕ (Fin s × Fin d))

def leftHalf {s : ℕ} (j : Fin s) : Fin (2*s) := ⟨2*j.val, by omega⟩
def rightHalf {s : ℕ} (j : Fin s) : Fin (2*s) := ⟨2*j.val+1, by omega⟩

def originalSide {d s : ℕ} {V E : Type} (a : Side d V) : Side d (Cell V E s) :=
  ⟨.inl a.cell, a.frame⟩

def seam {d : ℕ} {V E : Type} (T : Diagram d V E) (s : ℕ) (e : E) (j : Fin (s+1)) :
    Bool → Side d (Cell V E s)
  | false => if h : j.val = 0 then originalSide (T.side e false)
      else ⟨.inr (e,rightHalf ⟨j.val-1,by omega⟩), 1⟩
  | true => if h : j.val < s then ⟨.inr (e,leftHalf ⟨j.val,h⟩), 1⟩
      else originalSide (T.side e true)

def refine {d : ℕ} {V E : Type} (T : Diagram d V E) (s : ℕ) :
    Diagram d (Cell V E s) (Joint d E s) where
  side
    | (e,.inl j), b => seam T s e j b
    | (e,.inr (j,i)), b =>
      ⟨.inr (e, if b then rightHalf j else leftHalf j), Equiv.swap 0 i.succ⟩

/-- The number of pillows in equation (1), truncated at zero. -/
def layers (n : ℕ) := 2 * Nat.clog 2 n - 1

/-- A zero-dimensional triangulation needs no pillows. -/
def depth (d n : ℕ) := if d = 0 then 0 else layers n

/-- The shorter stacks used for the leading constant in the abstract. -/
def shortLayers (d n : ℕ) := if d ≤ 1 ∨ n ≤ 5 then 0 else Nat.clog 2 n

end Lax919488.StackedPillows
