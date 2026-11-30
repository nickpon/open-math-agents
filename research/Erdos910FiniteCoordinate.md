# Finite-to-one real coordinates in Erdős 910(i)

**Theorem.** Let $X$ be a subspace of a $T_1$ space. Suppose $X$ contains a nondegenerate connected subspace $Z$ admitting a continuous map $f:Z\to\mathbb R$ with finite fibers. Then some nondegenerate connected subspace of $X$ is not homeomorphic to $X$. The cardinalities of the fibers may be unbounded. The theorem in the standalone Lean file is `witness_of_finite_coordinate_subspace`. [Standalone Lean proof](Erdos910FiniteCoordinate.lean)

In particular, any counterexample to the unrestricted Euclidean problem would have to avoid such a coordinate on every one of its nondegenerate connected subspaces. A fiber is the inverse image of one real value. Nondegenerate means that a space contains at least two points.

## Connected crossings

Let $D$ be connected and suppose that $a<b$ are attained values with finite fibers. Every nonempty relatively clopen part of the closed slab $f^{-1}[a,b]$ meets an endpoint fiber. Indeed, a clopen part missing both ends is closed in $D$ because the slab is closed. It is open in $D$ because its points lie over $(a,b)$. Its complement contains the endpoint fibers, contradicting connectedness.

Intersections with the union of the two finite endpoint fibers distinguish the clopen subsets of the slab. Two clopen sets with identical traces would have clopen symmetric difference missing all endpoints. Thus there are only finitely many clopen sets, and their minimal nonempty pieces are clopen connected components. Some component crosses the slab, meeting both endpoint fibers. Otherwise the union of components meeting the left end and the union of the remaining components extend to a closed separation of $D$ upon adjoining the lower and upper exteriors, respectively.

## Two disjoint connected subsets

Take one good left endpoint $a$ and strictly increasing good right endpoints $b_n>a$, where a good level is one with a finite fiber. There are finitely many crossing components of each slab $[a,b_n]$. Each crossing component of an outer slab contains a crossing component of the preceding slab. To see this, apply the preceding argument inside the outer component. The component of the entire inner slab containing the resulting crossing also lies in the outer component by maximality. König’s lemma now supplies nested crossing components $C_n$.

Their union $W$ is connected. Any two points of $W$ lie in some connected $C_n$. Within $C_{n+2}$, the slab $[b_{n+1},b_{n+2}]$ contains another connected crossing. This crossing is nondegenerate and disjoint from $C_n$. Hence every pair of points of $W$ can be kept in one connected subset while a disjoint nondegenerate connected subset remains. This property is preserved by homeomorphisms.

## Descent on the size of a fiber

Suppose every nondegenerate connected subspace of $X$ were homeomorphic to $X$. The property just obtained would hold in every such subspace. Consider a connected crossing of a closed slab with good endpoints. In it, choose a point at each end. There exist disjoint connected subsets $A,B$, with $A$ containing these two points and $B$ nondegenerate. The image of $A$ covers the entire slab interval. Thus at each value attained by $B$, one point of the original fiber already belongs to $A$ and is unavailable to $B$.

If a uniform bound $k$ holds at a dense set of levels on this interval, those fibers in $B$ have size at most $k-1$. Its image is again a nondegenerate interval, since a connected nondegenerate subset of a $T_1$ space cannot fit in one finite fiber. Repetition gives a zero bound on a dense set of attained values, a contradiction. The same reasoning works when a single fiber may be infinite outside the good levels, provided every fiber is totally disconnected.

For a finite-to-one coordinate, the sets of levels of multiplicity at most $k$ cover the real line as $k$ runs through the natural numbers. In any nonempty open interval of attained values, Baire's theorem gives a smaller open interval on which one such set is dense. This supplies the bound and endpoints used above.

## The remaining case

A nondegenerate widely connected space has every nondegenerate connected subset dense. Deleting a point preserves connectedness, since a separation would give a nondense connected subset by adjoining the deleted point to one side. The puncture is again widely connected, so the same applies to a finite deletion. Consequently every internal level of any nonconstant continuous real function on such a space has infinite fiber. Indeed, removing an internal level separates the lower values from the upper values. All nondegenerate connected subspaces of a widely connected space inherit wide connectedness. This supplies examples beyond the finite-coordinate theorem. The existence of a Euclidean space all of whose nondegenerate connected subspaces are homeomorphic to itself remains unresolved by these results. [Connected puncture lemma](Erdos910RudinPunctures.lean)
