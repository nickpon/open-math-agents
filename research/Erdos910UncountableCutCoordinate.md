# A real coordinate obtained from uncountably many cut points

Let \(X\) be a connected second-countable metric space with uncountably many cut points. There are two points \(a,b\) and a continuous surjection \(f:X\to[0,1]\) taking them to the two endpoints, with the following properties.

- In every nonempty open subinterval there are uncountably many distinct values \(t\) with \(f^{-1}(t)\) a singleton.
- For every \(0<t<1\), both strict halfspaces \(\{f<t\}\) and \(\{f>t\}\) are connected.
- If \(X\) is a Euclidean counterexample to Erdős 910(i), the boundary in \(X\) of every interior level fiber has size strictly less than \(\mathfrak c\). Every fiber containing a nondegenerate connected subset has nonempty interior. There are at most countably many such levels.

The density asserted for singleton fibers is density of their values in the interval. It need not be density of their points in the domain.

## Constructing the coordinate

The cut points at which the puncture admits three mutually disjoint nonempty clopen pieces are countable. One proof associates three members of a fixed countable dense sequence to the three open arms; the same triple cannot be so separated at two different cut points. Thus uncountably many cut points have exactly two connected open sides. For each, some ordered pair in the dense sequence is separated by the two sides. By countability, fix distinct \(a,b\) separated by uncountably many such cut points \(P\). Denote the sides at \(p\) by \(L_p,R_p\), containing \(a,b\), respectively. The three-arm theorem has a kernel-checked proof in [Erdos910Cut.lean](Erdos910Cut.lean). Whyburn's theorem on potential order gives related structure for uncountable families of cuttings. [Whyburn, *Non-separated cuttings of connected point sets*, Theorem 3](https://scispace.com/pdf/non-separated-cuttings-of-connected-point-sets-179o5t0avm.pdf)

The usual separation order on \(P\) puts \(p<q\) exactly when \(q\in R_p\). Indeed, when \(q\in R_p\), the connected set \(L_p\cup\{p\}\) avoids \(q\), contains \(a\), and is contained in \(L_q\). The connected set \(R_q\cup\{q\}\) is likewise contained in \(R_p\). The case \(q\in L_p\) reverses these inclusions. This gives a strict total order. For \(p<q\), the open middle \(R_p\cap L_q\) is nonempty. Otherwise \(L_q=L_p\cup\{p\}\) would be both open and closed with nonempty complement in \(X\).

Choose a dense sequence \((d_n)_{n\ge0}\) and put \(j(p)=\sum_{n\ge0}2^{-n-1}\mathbf 1_{L_p}(d_n)\). It is strictly increasing: the inclusion of left sides is strict on the nonempty open middle. The uncountable set \(j(P)\subset[0,1]\) has a nonempty closed perfect set \(H\) of condensation points and \(j(P)\setminus H\) is countable, by second countability. Choose a nonatomic probability measure \(\mu\) on \(H\) with full support. For example, in each member of a countable relative base choose a Cantor subset carrying its nonatomic Bernoulli probability, and take a positive weighted sum. Let \(F(t)=\mu(({-}\infty,t])\) and \(u_p=F(j(p))\). The function \(F\) is continuous. The set of \(u_p\) has uncountably many distinct values in every open subinterval of \([0,1]\). Indeed, the inverse image of such an interval meets \(H\) in a nonempty relatively open subset, hence contains uncountably many points of \(j(P)\). A level of \(F\) contains at most two points of \(H\) since a nonconstant interval lying between points of \(H\) has positive measure whenever it meets \(H\) in its interior. Outside \(H\) only countably many points of \(j(P)\) remain.

Define
\[
 f(x)=\sup\bigl(\{u_p:p\in P,\ x\in R_p\}\cup\{0\}\bigr).
\]
The ordering gives \(f\le u_p\) on \(L_p\), \(f\ge u_p\) on \(R_p\), and \(f(p)=u_p\). For the last equality approximate \(u_p\) from below by values \(u_q<u_p\); then \(p\in R_q\). Thus for \(0<t<1\),
\[
 \{f<t\}=\bigcup_{u_p<t} L_p,\qquad
 \{f>t\}=\bigcup_{u_p>t} R_p.
\]
The same identities for the relevant nontrivial rays at 0 and 1 follow by the same argument. Both unions are open and nested unions of connected sets. Since \(f(a)=0\) and \(f(b)=1\), continuity and connectedness yield surjectivity.

Only countably many reals are values of local maxima or minima of \(f\): a local maximum value is the supremum on some member of a countable neighborhood base and the minimum argument is dual. If \(f(x)=u_p\) with \(x\ne p\), then \(x\) lies in either \(L_p\) or \(R_p\) and attains an extremum on that neighborhood. Discard these countably many values. All remaining cut values have singleton fibers.

## Cardinal control of the exceptional fibers

Suppose \(X\) satisfies the exact homeomorphism property. Whenever \(A\subseteq X\) is nondegenerate and connected, its relative closure adds fewer than \(\mathfrak c\) points. Otherwise adjoining arbitrary subsets of this remainder gives \(2^{\mathfrak c}\) connected subspaces, but a fixed separable metric space has at most \(\mathfrak c\) homeomorphic images in \(X\). [Formal remainder bound](Erdos910WidelyConnected.lean)

For \(0<t<1\), both strict halfspaces are nondegenerate and connected. Their boundaries have cardinality below \(\mathfrak c\). The fiber boundary is contained in their union, so also has cardinality below \(\mathfrak c\). Consequently a fiber with empty interior has cardinality below \(\mathfrak c\), and has no nondegenerate connected subset by the intermediate value theorem applied to a distance function. Since the interiors of different fibers are disjoint open sets in a second-countable space, there are only countably many which can contain connected subsets of size greater than one.

These conclusions leave open the case of countably many exceptional levels with nonempty interiors distributed densely along the coordinate, and they do not apply automatically when \(X\) has only countably many cut points.

## A branch is necessary in every closed slab

Suppose all connected nondegenerate subspaces of \(X\) are homeomorphic. Choose two interior cut values \(s<t\) whose fibers are singletons \(p,q\) and whose cuts have the two connected sides used above. Write \(W=f^{-1}([s,t])\) and \(V=f^{-1}((s,t))\). Clamping the parts below \(s\) and above \(t\) to the corresponding singleton points gives a continuous retraction of \(X\) onto \(W\), so \(W\) is connected. Every open or half-open slab with singleton endpoints is connected too, as an increasing union of such closed slabs with singleton endpoints. In particular \(p,q\) are non-cut points of \(W\).

The space \(V\) has no pair of points separated by every cut point of \(V\). Given any pair, choose a singleton cut level strictly between \(s\) and both coordinate values of the pair. The point at that level cuts \(V\), while the open slab on its higher side is connected and contains both points. This proves the failure for every pair, irrespective of how separations after deletion might be chosen.

A homeomorphism \(W\cong V\) transports this intrinsic property, so some cut point \(r\) of \(W\) fails to separate \(p,q\). Since neither endpoint is a cut point, \(r\) is internal. In any separation of \(W\setminus\{r\}\), the endpoints lie together on one side. The other open side \(O\) does not contain either endpoint. The two wings obtained by restoring \(r\) are connected. The wing containing \(p,q\) crosses all levels between them and therefore contains all the singleton fibers there. The wing \(O\cup\{r\}\) misses all singleton levels, since \(r\) also cannot be the singleton of an interior level. Its nondegenerate connected image under \(f\) would contain a singleton level, so the coordinate is constant on that wing. Thus there is a nondegenerate connected space homeomorphic to \(X\) sitting at one level strictly between \(s,t\), with the nonempty open set \(O\) as its part away from its tip. The set \(O\) is open in \(X\) since it lies in the open slab. Its only possible boundary point in \(X\) is \(r\), since \(W\) is closed. The complement of \(O\) in \(X\) is connected: restore to the other wing the two connected closed outer parts meeting it at \(p,q\). In particular \(r\) is a genuine cut point of \(X\).

Consequently the countable exceptional levels with open flat portions must be dense in the whole coordinate interval and carry attached copies of \(X\). A configuration in which all cut points of such a closed slab separate its endpoints cannot be a counterexample, regardless of possible nontrivial continua or connected subspaces in individual fibers. The argument does not settle whether the required nested branching configuration can exist.
