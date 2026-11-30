# Countable compact sets of noncut points in Erdős 910(i)

Let X be a nondegenerate connected Euclidean subspace. If the set N of points whose removal leaves X connected is compact and countable, then X contains a nondegenerate connected subspace of another homeomorphism type. If N is nonempty, a single point can be removed to obtain such a subspace.

More generally, take any infinite connected T₁ space X. Form the transfinite Cantor–Bendixson derivatives of N in its own topology. Start with N, remove its isolated points at each successor step, and take intersections at limit steps. If one stage is finite and nonempty, remove any point p in that stage. The resulting space is connected because p lies in N. It has a different homeomorphism type from X, even when N is noncompact.

Indeed, any homeomorphism from X to its puncture restricts to a continuous injection from N into N missing p. For this restriction, one uses the fact that each noncut point of a puncture is also noncut in X. A continuous injection of N into itself maps every derivative into itself. This follows by transfinite induction, since such a map preserves accumulation points. On a finite derivative, this restriction must be onto. It therefore cannot omit p.

For nonempty countable compact metric N, some derivative is finite and nonempty. If every nonempty stage were infinite, compactness would give an accumulation point at every successor and a common point at each limit. The derivative sequence eventually stabilizes, yielding a nonempty compact perfect set. This set admits an injection from Cantor space, contradicting countability. When N is empty, the verified all-cut-point theorem supplies a connected subspace with a noncut point.

[Lean proof](Erdos910ScatteredNoncuts.lean) · [Noncut-point lifting lemma](Erdos910FiniteCut.lean)
