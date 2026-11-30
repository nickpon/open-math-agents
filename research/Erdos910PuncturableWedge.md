# A punctiform Euclidean space homeomorphic to each connected one-point deletion

**Proposition.** In ZFC there is a nondegenerate connected subspace of three-dimensional Euclidean space with a unique cut point, no uncountable compact subspace, and the following two properties.

- Deleting any finite set that avoids its cut point leaves a homeomorphic space.
- Its connected subspaces realize exactly as many homeomorphism types as there are subsets of the real line.

This distinguishes the one-point deletion test for Erdős 910(i) from the requirement involving every nondegenerate connected subset.

## A planar base

Use Erdős’s construction of a plane set B with a distinguished point p. The set B meets every closed separator of the plane. Apart from p it contains at most one point on each line through p, and all the represented lines have irrational slope. The construction enumerates the closed plane separators. A closed separator missing p meets continuum many lines through p, so a fresh irrational line is available at every stage. A separator through p is already met. Erdős proves this fact and gives the resulting construction on pp. 442–443. [Erdős, *Some remarks on connected sets* (1944)](https://users.renyi.hu/~p_erdos/1944-06.pdf)

For completeness, the geometric fact about separators follows without a cardinal regularity assumption. If the set of represented directions in the real projective line had cardinality less than the continuum, the complementary directions would be dense. The union of the corresponding complete lines through p would be a connected dense subset of the plane disjoint from the proposed closed separator. Its closure in the complement would be the entire complement, making that complement connected.

Interleave an additional requirement at each stage of the construction. Enumerate every nonempty perfect plane set and reserve one point of each such set that B will omit. The perfect sets and the closed separators each form a family of cardinality at most the continuum. The perfect set being considered contains continuum many points, so one can reserve a point outside all earlier selections and different from p. One then chooses the new separator point outside all the reserved points, on a previously unused irrational line. Before any stage strictly fewer than continuum many points or used angular directions are forbidden. This diagonalization ensures that B contains no nonempty perfect set. An uncountable compact metric space contains a Cantor subset, so all compact subsets of B are countable.

Every open disk contains a circle in its interior, and each circle separates the plane. Thus B is dense. If two open sets of the plane induced a separation of B, their intersection would be empty by density and their union would miss a closed separator. This contradicts the construction. Thus B is connected. The direction map from D = B minus {p} into the irrational part of the real projective line is continuous and injective. Distinct members of D can therefore be separated by a clopen subset of D. In particular D is totally separated. Every nondegenerate connected metric space has at least continuum many points, by the intermediate value theorem for the distance to a fixed point. Thus D has cardinality continuum.

## The rational sheets

Let S be the rationals in (0,1), and let r(x) be the Euclidean distance from x to p. Set

    W = { (x, t r(x)) : x in B, t in S }.

The point o = (p,0) is common to all the sheets with t fixed. Each sheet is homeomorphic to B. Their union W is connected. The map (x,t) ↦ (x,t r(x)) is a homeomorphism of D × S onto W minus {o}, which is totally separated. It follows that every nondegenerate connected subspace of W contains o. A compact subset of W projects to a countable compact subset of B, and each fiber of the projection is countable, so the compact subset is countable.

## A homeomorphism onto the punctured space

Fix (a,t₀) in D × S. Choose nested clopen sets C₀ ⊇ C₁ ⊇ … in D, with C₀ = D and intersection {a}. For every x different from a there is a clopen neighborhood of a missing x. The complementary open sets cover D minus {a}, a second-countable space. Take a countable subcover and successively intersect the corresponding clopen neighborhoods.

There is an increasing bijection h from S onto S minus {t₀}, since both have the order type of the rationals. Both orders are dense in (0,1), so this bijection and its inverse are continuous for the indicated subspace topologies. Choose a decreasing sequence Iₙ of small intervals intersected with S, each containing t₀ and having irrational endpoints, with diameter tending to zero. These sets are clopen in S. The orders on Iₙ and on Iₙ minus {t₀} both have the order type of the rationals. Choose an increasing homeomorphism from Iₙ minus {t₀} onto Iₙ. Compose h with that homeomorphism on the part whose image lies in Iₙ and leave h unchanged elsewhere. This gives an onto homeomorphism hₙ of S. Its distance from h is uniformly at most the diameter of Iₙ, and its inverse agrees with the inverse of h outside Iₙ.

Define a map on D × S by keeping the first coordinate. Use h on the fiber over a and hₙ on each fiber over Cₙ minus Cₙ₊₁. This bijects D × S onto its complement of the single point (a,t₀). Both directions are continuous on every clopen annulus. For sequences (xₘ,tₘ) → (a,t), the index of the annulus tends to infinity along the terms with xₘ different from a. Uniform convergence of hₙ to h and continuity of h give continuity on the fiber over a. For the inverse, any t different from t₀ has a neighborhood disjoint from every sufficiently late Iₙ. On that neighborhood all sufficiently late inverse maps agree with the inverse of h. This gives inverse continuity on the surviving fiber over a.

Set the value at o equal to o. Since both directions keep x and choose a height between zero and r(x), they are continuous at o. This gives a homeomorphism of W onto W minus the chosen point. Thus o is the unique cut point. Composing such homeomorphisms inductively handles any finite deletion away from o.

## A connected deletion of continuum many points

Fix t* in S and let A be the union of all sheets except the sheet indexed by t*. The common point o still belongs to A, so A is connected. For each remaining point of the omitted sheet, approximate t* by other rational parameters at the same x. Thus A is dense. The remainder W minus A has continuum many points, one for every point of D.

Every intermediate set between A and W is connected and nondegenerate. There are two to the power of the continuum many such sets. For each homeomorphism type, there are at most continuum many copies in Euclidean space, since a continuous map from a separable metrizable space to Euclidean space is determined by its values on a countable dense subset. It follows that these intermediate sets realize two to the power of the continuum distinct homeomorphism types.

This supplies actual homeomorphisms for all connected one-point deletions while giving a provable obstruction to using W for the full disproof. The planar base B and rational-sheet W both have only countable compact subsets.
