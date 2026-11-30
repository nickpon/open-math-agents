# A restriction on exteriors of connected closed subspaces

Write \(\mathfrak c=2^{\aleph_0}\) and let \(\mathfrak d\) be the dominating number for eventual domination on \(\mathbb N^{\mathbb N}\). Assume \(X\) is a connected nondegenerate Euclidean subspace such that all its nondegenerate connected subsets are homeomorphic to \(X\). Let \(H\) be a nonempty proper closed connected subset of \(X\), and put \(O=X\setminus H\). Quasi-components of \(O\) are the classes of points which cannot be distinguished by a relatively clopen subset of \(O\).

**Theorem.** If \(\mathfrak d<\operatorname{cf}(\mathfrak c)\), all but strictly fewer than \(\mathfrak c\) points of \(O\) belong to the interiors of countably many quasi-components of \(O\). Every nonempty open subset of \(O\) then meets the interior of some quasi-component. These interiors are taken in \(O\).

**Proof.** Use the counting bound \(2^{|\overline A^X\setminus A|}\leq\mathfrak c\) for any nondegenerate connected \(A\subset X\). It follows because every intermediate set between \(A\) and its closure is connected. Each homeomorphism type of separable metric space has at most \(\mathfrak c\) copies in Euclidean space, since continuous maps are determined on a countable dense set. In particular, the remainder of such an \(A\) in its closure is smaller than \(\mathfrak c\).

If \(W\subseteq O\) is relatively clopen, \(H\cup W\) is connected. In a separation of this set, the connected \(H\) lies entirely on one side. The other side \(E\) is open in \(W\) and hence open in \(X\). Also \(H\cup W\) is closed in \(X\) since \(O\setminus W\) is open in \(X\), so \(E\), being closed in \(H\cup W\), is closed in \(X\). Connectedness of \(X\) makes \(E\) empty. Arbitrary unions of these restored clopen parts are connected since all contain \(H\).

There is a continuous map \(q:O\to 2^{\mathbb N}\) whose fibers are exactly the quasi-components. Indeed, in \(O^2\) the open rectangles \(U\times(O\setminus U)\) over the clopen subsets \(U\) cover the open complement of the quasi-component relation. By second countability, select a countable subcover, and use the indicator functions of the selected clopens as coordinates of \(q\).

Choose a countable dense \(D\subset O\), and put \(B=q[D]\). If \(K\subseteq 2^{\mathbb N}\setminus B\) is compact, the set
\[
A=H\cup q^{-1}(2^{\mathbb N}\setminus K)
\]
is connected by the restored-clopen observation, since the open set in Cantor space is a union of clopens. It is dense in \(X\), since it contains \(D\cup H\), so it is nondegenerate. The counting bound gives \(|q^{-1}(K)|<\mathfrak c\).

The complement of a countable subset of Cantor space is a \(G_\delta\) Polish space. When nonempty it is a continuous image of Baire space. Baire space is covered by \(\mathfrak d\) compact sets: take a dominating family, close it under finite modifications, and use the compact products of the coordinatewise finite initial intervals below the resulting bounds. The images of this cover are compact in Cantor space and disjoint from \(B\). The cofinality assumption now shows \(|O\setminus q^{-1}(B)|<\mathfrak c\).

For a fiber \(Q\) of \(q\), \(H\cup(O\setminus Q)\) is connected by the same restored-clopen observation applied to the complement of the singleton code. Unless \(Q=O\), this set is nondegenerate and its closure contains the boundary of \(Q\) in \(O\). Thus \(|\partial_O Q|<\mathfrak c\). For \(Q=O\) the boundary is empty. Removing the boundaries of the countably many fibers whose codes belong to \(B\) proves the first assertion; the uncountable cofinality of the continuum suffices for this last countable union. Every nonempty relatively open subset of \(O\) has size \(\mathfrak c\) by connectedness of \(X\) and the intermediate value property of the distance to a point in a small relative ball. This gives the final assertion. ∎

For \(H=\{p\}\), the conclusion applies to dispersion points even if their punctures fail total separation. In the widely connected case the puncture itself is connected and the assertion allows its single quasi-component. The argument is a restriction on possible counterexamples in the specified cardinal regime; it supplies neither an absolute disproof nor a classification of the remaining punctures.
