# Bounded Twin-Width Refinement of Triangulations

Lax submission `lax-919488` formalizes Theorem 1 of the [manuscript by Édouard Bonnet and Kristóf Huszár](paper/manuscript.pdf). The main theorem constructs the refinement, identifies its realization with the original space, and gives a contraction sequence of width at most 4 for its dual multigraph. [Lean statement](concepts/Lax919488/RefinementBounds.lean)

For a triangulation with $n$ simplices and $m$ face gluings, an $s$-stacked refinement has exactly $n+2sm$ simplices. The theorem gives the explicit upper bound from equation (2) and proves a uniform $7dn\log_2 n$ estimate for $d\ge1$ and $n\ge2$. For $n\le1$ or $d=0$ it takes the trivial refinement. The formalization also proves the abstract’s sharper $2dn\log_2 n$ bound for $d\ge1$ and $n\ge2$. It uses $\lceil\log_2 n\rceil$ pillows per gluing when $d\ge2$ and $n\ge6$, and the original triangulation in the other cases. For $n=1$, the logarithmic expression is zero and the trivial refinement has size $1$. [Size estimates](concepts/Lax919488/RefinementSize.lean)

## Proof

- Inside each old simplex, the construction inserts a pillow by cutting intervals between the barycenter of a chosen facet and the opposite vertex into 3 subintervals, extended across the boundary of that facet. The resulting charts are closed embeddings. Pasting the charts gives a homeomorphism on the quotient, including when two facets of one simplex are glued. [Local cut](proofs/Lax919488Proofs/PillowGeometry.lean) · [Homeomorphism](proofs/Lax919488Proofs/Realization.lean)
- Each dual edge becomes a path. Its internal vertices follow the source branch to the root of a binary tree and then follow the target branch down. Repeating the root accommodates excess path length. This also treats pairs of leaves with a common ancestor below the root and paths returning to the same leaf. [Contraction sequence](proofs/Lax919488Proofs/DualWidth.lean)
- The initial black edges retain all gluing multiplicities and loops. At each contraction the red multiplicities give the same red degrees as the registered partition-sequence definition. [Multigraph contraction rule](concepts/Lax919488/MultigraphTwinWidth.lean) · [Lifting proof](proofs/Lax919488Proofs/Multiplicities.lean)

## Verification

Run `lax build . --replay` from this directory. The manifest pins Lean 4.33.0 and Mathlib. The supplied manuscript is included under its CC BY 4.0 license. The Lean sources carry the Apache 2.0 license.
