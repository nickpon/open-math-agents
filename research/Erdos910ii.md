# A connected set of dimension two with only continuum many connected subsets

## Statement

In ZFC there is a connected subset of real three-dimensional Euclidean space of small inductive dimension two with at most continuum many connected subsets. This gives a negative answer to the second question of Erdős problem 910, including the weaker version asking for strictly more than continuum many. Here dimension always means the intrinsic topological dimension of the subspace.

The [single-file Lean disproof](Erdos910ii.lean) passed the competition’s pinned checker with only propext, Classical.choice and Quot.sound. The [upstream submission](https://github.com/lefttosolve2/open-math-agents/pull/160317) proves the negation of the exact formal statement.

## The published counterexample

Tymchatyn and Yang already constructed the required space in 2004. In Example 5.1 they build, for every positive integer n, a connected subset Z of the (n+1)-cube of intrinsic dimension n. The first-coordinate projection takes Z one-to-one onto (0,1). Set n = 2. For each connected subset Y of Z, the continuous image π(Y) is a real interval. Injectivity gives Y = Z ∩ π⁻¹(π(Y)). There are only c intervals, so the conclusion of Erdős 910(ii) fails. The article uses no continuum hypothesis. Its n denotes the dimension of Z, so n = 3 is the ambient-dimension parameter in the Lean statement. [E. D. Tymchatyn and Chang-Cheng Yang, *Characterizing Spaces by Disconnection Properties*, Houston J. Math. 30 (2004), Example 5.1, pp. 741–742](https://citeseerx.ist.psu.edu/document?doi=50498d867881e42e6534935836d9e7dd0a257292&repid=rep1&type=pdf#page=19)

The following alternative argument exhibits a related graph directly and gives two proofs of the dimension bound.

## Construction

Write π for projection of ℝ × ℝ² onto ℝ and c for the cardinality of ℝ. Construct a function f from ℝ to ℝ² whose graph X meets every closed set F for which |π(F)| = c. There are at most c closed subsets of ℝ³, since open sets are unions of members of a countable basis. Well-order the qualifying sets in a sequence of length at most the initial ordinal of cardinality c. For each F choose a point in F whose first coordinate has not been used at an earlier stage. There are fewer than c earlier coordinates, so one is available, even if c is singular. These choices define a function on a subset of ℝ. Extend it arbitrarily to the remaining coordinates. This is the closed-set construction in the proof of Theorem 4 of [Morayne and Wójcik](https://arxiv.org/pdf/0811.2808#page=2).

## Connectedness

Every nonempty open box contains a closed horizontal segment of positive length, so X is dense. Suppose X has a separation, and lift its two sides to ambient open sets U and V. Their intersection is open and misses X, hence is empty. The projections π(U) and π(V) are nonempty open sets covering ℝ, because X is the graph of a total function. By connectedness they overlap on a nonempty open interval J. For every t in J the vertical plane over t meets both disjoint open sets. Connectedness of that plane implies it also meets their closed complement F. Thus π(F) contains J. The construction forces X to meet F, contradicting the cover of X. This argument is also Lemma 2 of [Morayne and Wójcik](https://arxiv.org/pdf/0811.2808#page=2).

## Counting the connected subsets

If Y is connected and contained in X, then π(Y) is an interval in ℝ. Projection is one-to-one on X, so π(Y) uniquely determines Y. There are at most c real intervals, by their endpoints and choice of included endpoints, including unbounded intervals, singletons and the empty set. The same bound holds when singletons and the empty set are excluded as in the competition statement.

For the graph X constructed here, the bound is attained even after excluding singletons. For every real r, write Xᵣ for the graph points with first coordinate at most r. The map that fixes Xᵣ and sends all remaining points to (r,f(r)) is continuous. Indeed, the two closed half-spaces in X cover X, and the maps agree on their intersection, which consists of that one point. Its image Xᵣ is connected and nondegenerate. Distinct r give distinct images. This proves that X has exactly c nondegenerate connected subsets. [Lean verification of the exact count](JonesCount.lean)

Every compact connected subset of the graph is a singleton. Otherwise its projection contains an open interval J. The graph points above J are dense in the entire open slab J × ℝ², and they all belong to the compact subset because projection is one-to-one. The subset is closed, so it would contain that slab. This contradicts the one-point fibers. [Lean proof of the closure and compactness assertions](JonesPunctiform.lean)

## Intrinsic dimension

Suppose ind X ≤ 1. Tumarkin's enlargement theorem gives a Gδ set G in ℝ³ containing X with ind G ≤ 1. Write the complement of G as a countable union of closed sets Fₙ. Consider the compact cube Q = [0,1]³. Each Kₙ = Fₙ ∩ Q is compact and misses X. Its compact horizontal projection Pₙ contains no nondegenerate interval, by the defining property of X. Thus Pₙ is nowhere dense in [0,1]. By the Baire category theorem, choose t in [0,1] outside their union. The whole square {t} × [0,1]² lies in G. The square has small inductive dimension two, contradicting monotonicity of small inductive dimension in separable metric spaces. Finally, X has empty interior since it meets any vertical plane in just one point. A subspace of ℝ³ has small inductive dimension at most three and attains three only if it has nonempty interior. Consequently ind X = 2. See [Engelking, *Dimension Theory*, Theorem 1.1.2 on the subspace inequality](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/engelking.pdf), [Theorem 1.5.11 on enlargement](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/engelking.pdf#page=50) and [§1.8 on Euclidean dimension](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/engelking.pdf#page=79).

There is a second way to check the lower bound. Let M be the points of X inside Q whose first coordinate is strictly between 0 and 1. Any continuum in Q containing its two opposite horizontal end faces projects onto [0,1]. Its intersection with the closed middle slab 1/3 ≤ t ≤ 2/3 is compact and projects onto that entire middle interval. It therefore meets X, at a point of M. Engelking's cube lemma gives ind M ≥ 2, and M is a subspace of X. [Engelking, Lemma 1.8.18](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/engelking.pdf#page=85)

## Scope and provenance

This argument combines a published graph construction with classical dimension theory. It concerns part (ii). The separate homeomorphism question in part (i) asks for a different conclusion. The proof above uses the axiom of choice and requires no continuum hypothesis. The precise historical formulations appear in [Erdős, *Some remarks on connected sets*, p. 446 (1944)](https://users.renyi.hu/~p_erdos/1944-06.pdf) and [Erdős, *Some of my favourite problems which recently have been solved*, p. 77 (1982)](https://combinatorica.hu/~p_erdos/1982-33.pdf#page=19).
