# A σ-compact neighborhood suffices for Erdős 910(i)

Let X be a connected subset of Euclidean space with at least two points. If X has a σ-compact subspace whose interior relative to X is nonempty, then X contains a connected nondegenerate subset that is not homeomorphic to X. In particular, this holds for every connected nondegenerate Fσ subset of Euclidean space.

The local statement is that any σ-compact neighborhood U in a connected nondegenerate metrizable space contains a nondegenerate compact connected subset. Write U as a union of compact sets Kₙ. If the conclusion fails, every component of every Kₙ is a singleton, since components of compact Hausdorff spaces are compact. Each Kₙ is therefore compact and totally disconnected.

Pick p in the interior of U and q distinct from p. Start with the two disjoint closed sets {p} and (X ∖ int U) ∪ {q}. Given the two closed sets at step n, divide Kₙ into complementary clopen pieces that contain their respective intersections with Kₙ. Such a division exists by compactness and total disconnectedness. Adjoin the respective pieces to the two closed sets, then use normality to enlarge both to disjoint closed neighborhoods. At every step each old closed set lies in the interior of its successor. The two increasing unions are open, disjoint, nonempty and cover X, contradicting connectedness.

Let A be a nondegenerate compact connected subset so obtained. If all points of A are cut points, the verified [cut-point theorem](Erdos910Cut.lean) gives the requested witness. Otherwise remove a noncut point p. Its complement in A remains connected and has at least two points. It cannot be closed in A, since it is nonempty and open and A is connected. Thus A is compact while A ∖ {p} is noncompact, so these two subsets cannot both be homeomorphic to X.

This leaves spaces in which every nonempty relatively open portion fails to have a σ-compact neighborhood. The argument also applies to connected subspaces of X with such a neighborhood, since the resulting compact connected subset is contained in X.
