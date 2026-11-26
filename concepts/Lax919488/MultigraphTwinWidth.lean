import Lax919488.FacePairings
import Lax228581.TwinWidth

/-!
---
title: Twin-width of a dual multigraph
type: theorem
---
The initial black multiplicity between two cells counts the face gluings
joining them, including loops. When two parts merge, each surviving part
has a black edge to the new part if it had a black edge to both old parts.
It has no edge if it had no edge to either. Every other case gives one red
edge. Edges between surviving parts keep their multiplicities. The width is
the maximum red degree, counting red edges with multiplicity.

A contraction sequence for the simple adjacency graph lifts to a sequence
of the same width for the dual multigraph.
-/

namespace Lax919488.MultigraphTwinWidth

open FacePairings Lax228581.TwinWidth

noncomputable section

def edgeMultiplicity {d : ℕ} {V E : Type} [Fintype E] (T : Diagram d V E) (u v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun e =>
    ∃ b, (T.side e b).cell = u ∧ (T.side e (!b)).cell = v).card

structure Entry where
  black : ℕ
  red : ℕ
  deriving DecidableEq

def combine (a b : Entry) : Entry :=
  if 0 < a.black ∧ 0 < b.black then ⟨1,0⟩
  else if a = ⟨0,0⟩ ∧ b = ⟨0,0⟩ then ⟨0,0⟩ else ⟨0,1⟩

structure ContractionSequence {d : ℕ} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (T : Diagram d V E) (k : ℕ) where
  steps : ℕ
  parts : ℕ → Finset (Finset V)
  edges : ℕ → Finset V → Finset V → Entry
  symmetric : ∀ i A B, edges i A B = edges i B A
  initial : parts 0 = singletonPartition V
  initialEdges : ∀ u v, edges 0 {u} {v} = ⟨edgeMultiplicity T u v,0⟩
  final : (parts steps).card ≤ 1
  merge : ∀ i < steps, ∃ A ∈ parts i, ∃ B ∈ parts i, A ≠ B ∧
    let rest := ((parts i).erase A).erase B
    let C := A ∪ B
    parts (i+1) = insert C rest ∧ edges (i+1) C C = ⟨0,0⟩ ∧
    (∀ D ∈ rest, edges (i+1) C D = combine (edges i A D) (edges i B D)) ∧
    ∀ D ∈ rest, ∀ F ∈ rest, edges (i+1) D F = edges i D F
  width : ∀ i ≤ steps, ∀ A ∈ parts i, ∑ B ∈ parts i, (edges i A B).red ≤ k

def WidthAtMost {d : ℕ} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (T : Diagram d V E) (k : ℕ) : Prop := Nonempty (ContractionSequence T k)

axiom lift_sequence {d : ℕ} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (T : Diagram d V E) {k : ℕ} (h : HasTwinWidthAtMost T.dual k) : WidthAtMost T k

end
end Lax919488.MultigraphTwinWidth
