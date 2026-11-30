# Removing closed sets from dense connected subspaces of Cantor suspensions

Let \(C\) be a Cantor space, let \(T:C\to C\) be a minimal homeomorphism, and let \(K=(C\times[0,1])/((z,1)\sim(Tz,0))\) be its suspension. A leaf is an orbit of the suspension flow. Every leaf is dense. No leaf is periodic, since a periodic point of \(T\) would have finite dense orbit.

**Deletion theorem.** If \(X\subseteq K\) is dense and connected, and the closed set \(F\subseteq K\) misses one entire leaf, then \(X\setminus F\) is dense and connected. No restriction on the number of points of \(X\) on each leaf is needed.

## The local obstruction to a separation

Let \(U,V\) be disjoint open subsets of \(K\). Suppose a compact flow segment of positive length \(L\) begins in \(U\), ends in \(V\), and misses \(F\). At the phase of its initial point choose a transverse section naturally identified with \(C\). A small nonempty clopen neighborhood \(B\) of the initial transverse coordinate can be chosen so that the compact tube
\[
  J=\{\phi_t(b):b\in B,\ 0\le t\le L\}
\]
misses \(F\), has bottom in \(U\), and has top in \(V\). Here \(\phi\) denotes the flow. This follows from continuity on a compact time interval. Shrink \(B\) further so that \(B,T(B),\dots,T^N(B)\) are pairwise disjoint for some integer \(N>L+1\), using aperiodicity at the initial point. The tube is then a product and every first return time from \(B\) to \(B\) strictly exceeds \(L\).

Write \(r(b)\) for the positive integer first return of \(b\in B\), and \(R(b)=T^{r(b)}b\) for its return point. Minimality and compactness give bounded return times in both directions: the forward iterates of every point meet \(B\), and a finite subcover by inverse iterates gives a uniform time bound. The sets on which \(r(b)\) takes each value are clopen in \(B\). The return map is a homeomorphism with inverse defined by the preceding visit. Thus \(K\) can equally be written as a suspension over \(B\) using the time strips \(0\le t\le r(b)\) and identifying \((b,r(b))\) with \((R(b),0)\). Indeed, flowing along each strip defines a continuous bijection from this compact quotient to the Hausdorff space \(K\) because every leaf visits \(B\) in both directions.

Set \(S=J\setminus(U\cup V)\). On \(K\setminus S\) define a continuous map to \(B\) as follows. On \(0\le t\le L\) send \((b,t)\) to \(b\) on the part in \(U\) and to \(R(b)\) on the part in \(V\). On \(L\le t\le r(b)\) send every point to \(R(b)\). The two open sides in the first domain give a continuous branch choice, the top lies in \(V\), and the upper strip value agrees with the bottom value at the roof identification. This gives continuity by pasting on the two time intervals and descent to the quotient. Every fiber over \(b\) is contained in the two consecutive compact leaf segments from \(R^{-1}(b)\) to \(b\) and from \(b\) to \(R(b)\). Their union is a proper compact arc: the flow is injective along any finite time interval in this aperiodic suspension, and a single leaf meets a global phase section on only countably many points.

Consequently any connected subset of \(K\setminus S\) maps to one point of the totally disconnected set \(B\) and is contained in a proper compact arc. In particular no dense connected subset of \(K\) can avoid \(S\).

## Proof of the deletion theorem

The closed set \(F\) misses a dense leaf, so its interior is empty. Since \(K\setminus F\) is open dense and \(X\) is dense, \(X\setminus F\) is dense in \(K\). If this subspace were disconnected, choose nonempty ambient opens \(U,V\) inducing its two sides. These opens are disjoint because their intersection misses the dense subspace. A leaf missing \(F\) runs from \(U\) to \(V\) in positive time: both forward semiorbits of the minimal suspension and the full orbits are dense. The compact tube \(J\) above misses \(F\). Its separator \(S=J\setminus(U\cup V)\) misses \(X\), since \(X\setminus F\subseteq U\cup V\), contradicting the local obstruction.

## Consequences for Erdős 910(i)

A nondense connected subset of \(K\) is contained in an embedded compact arc. In fact, its compact connected closure misses a small clopen transverse slice \(B\). Cutting at \(B\) gives the open return strips \(0<t<r(b)\) with a continuous projection to \(B\). The connected closure lies in a single strip. Every nondegenerate subspace connected in an embedded arc is an interval and contains nondegenerate connected subsets of distinct homeomorphism types (a closed subinterval and its open interior suffice).

For a dense connected candidate \(X\), suppose every nondegenerate connected subspace is homeomorphic to \(X\). For every closed \(F\) missing a leaf, the deletion theorem and density show that
\[
  2^{|X\cap F|}\le \mathfrak c,\qquad |X\cap F|<\mathfrak c.
\]
Indeed, adjoining an arbitrary subset of \(X\cap F\) to the dense connected complement preserves connectedness. Each homeomorphism type has at most \(\mathfrak c\) copies in the second-countable metrizable suspension, since a continuous map from a separable domain is determined by its values on a countable dense set. Every compact segment of a leaf misses a different leaf, so the countable cover of a leaf by compact segments also excludes in ZFC any candidate contained in a single leaf, using \(\operatorname{cf}(\mathfrak c)>\aleph_0\).

Let \(H\subseteq C\) be closed nowhere dense. The suspension image of \(H\times[0,1]\) is compact. It misses the entire leaf of any point whose transverse coordinate avoids \(\bigcup_{n\in\mathbb Z}T^n(H)\); such a point exists by Baire's theorem. From any cover of the Cantor transversal by \(\kappa\) closed nowhere dense sets we therefore obtain a cover of \(X\) by \(\kappa\) sets each of size less than \(\mathfrak c\). A dense connected \(X\) has size \(\mathfrak c\), as follows by taking a continuous distance function with nondegenerate interval image. Hence \(\kappa\geq\operatorname{cf}(\mathfrak c)\). Splitting meager sets into countably many closed nowhere dense supersets yields the necessary condition
\[
 \operatorname{cov}(\mathcal M)\geq\operatorname{cf}(\mathfrak c).
\]

This also applies to the dyadic solenoid, the suspension of the adding-one homeomorphism of the 2-adic Cantor integers. In models with smaller category covering number than continuum cofinality no subspace of any minimal Cantor suspension provides the desired counterexample, even when the candidate has no dispersion point. Such models are given, for example, by Goldstern, Kellner, Mejía and Shelah, Theorem 3.1. The forcing result is external to this elementary topological argument. The deletion theorem and its consequences here are mathematical proofs; no Lean formalization of the suspension geometry is claimed. [Goldstern et al., *Cichoń's maximum without large cardinals*](https://doi.org/10.4171/jems/1178)
