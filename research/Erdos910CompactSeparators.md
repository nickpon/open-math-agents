# Compact separators in Erdős 910(i)

Let X be a connected Euclidean subspace with at least two points and only finitely many cut points. If a compact set K avoids every cut point and its deletion disconnects X, then X has a nondegenerate connected subspace of a different homeomorphism type. The compact set may be countably infinite.

If K is uncountable, the finite-cut-point theorem already applies. Suppose K is countable. Every nonempty open subset of X has cardinality at least that of the real line, so the complement of K is dense. Assume all nondegenerate connected subspaces are homeomorphic to X. For a connected complement of any subset of K, old cut points persist by density, and all of them lie outside K. Finiteness and homeomorphism then show that this complement has no new cut points. The countable compact deletion theorem consequently keeps the complement of K connected, contrary to the separator hypothesis.

In particular, it suffices that one noncut point x have a neighborhood basis of open sets with compact relative boundary. Take another point y and a neighborhood of x whose closure avoids y and all cut points. Inside it choose a basis neighborhood V. The frontier of V separates x from y and is disjoint from all cut points.

[Lean proof](Erdos910CompactSeparators.lean) · [Countable compact deletion](Erdos910SmallSeparator.lean) · [Finite cut points](Erdos910CutPoints.lean)
