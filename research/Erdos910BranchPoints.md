# Compact sets of branch points in Erdős 910(i)

Fix an integer k ≥ 2. Say a point has branching order at least k when its complement can be partitioned into k disjoint nonempty open parts. In a connected T₁ space X, suppose the set S of all such points is nonempty and compact. Either of the following additional conditions suffices to produce a nondegenerate closed connected subspace of a different homeomorphism type.

- S contains two or more points.
- No point of X has branching order at least k + 1.

For example, a single point of maximal finite branching order suffices, even if the ordinary cut points of X form a noncompact set. The order used here counts a finite clopen partition of the puncture and makes sense without local connectedness.

An oriented separation at an ordinary cut p gives a closed side W = U ∪ {p}. For a point q inside U, collapsing the opposite side to p is a continuous retraction from the punctured X onto the punctured W. Pulling a partition back along this surjection preserves all its nonempty parts. At p itself, every partition of W minus p extends to X minus p with one additional part, namely the opposite open side. Consequently every point of order at least k in W has order at least k in X.

Use the compact-set descent theorem with S as the compact set. It produces a nondegenerate connected wing W either disjoint from S or with no ambient cut in U. In the first case W has no point of order at least k. In the second case only its tip can have that order. If S has two points, neither type of wing is homeomorphic to X. If X admits no point of order k + 1, the tip cannot have order k within W, since its partition would extend by an extra part in X. This again distinguishes W from X.

[Lean proof](Erdos910BranchPoints.lean) · [Compact-set descent](Erdos910CompactCuts.lean)
