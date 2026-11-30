# Locally connected spaces in Erdős 910(ii)

Let $X$ be a locally connected metric space of small inductive dimension greater than one. It contains at least $2^{\mathfrak c}$ distinct connected subsets with more than one point. When $X$ is a Euclidean subspace, this is the largest possible number. The [standalone Lean proof](Erdos910LocallyConnected.lean) includes the ambient-subset formulation used in the competition.

A metric space with fewer than $\mathfrak c$ points has a basis of clopen balls. For fixed $x$ and any $r>0$, choose $s\in(0,r)$ outside the range of $y\mapsto d(y,x)$. The open and closed balls of radius $s$ agree. Consequently the space has small inductive dimension at most zero.

The connected open sets form a basis of $X$. If every such set had frontier of cardinality less than $\mathfrak c$, all these frontiers would have dimension at most zero. The defining basis criterion would give $\operatorname{ind}X\le 1$. Thus some connected open $U$ has at least $\mathfrak c$ frontier points. It has more than one point, since an open singleton in a metric space has empty frontier.

For every subset $S\subseteq\partial U$, the set $U\cup S$ lies between $U$ and its closure and is connected. Its intersection with the frontier recovers $S$. This gives the asserted lower bound, including for Euclidean subspaces with empty ambient interior.

Juhász and van Mill prove in Corollary 3.6 that every compact metric space of dimension at least two has more than continuum many connected subsets, even with a pairwise almost-disjointness requirement. Their proof invokes Bing's theorem on indecomposable subcontinua. The full question in 910(ii) permits connected Euclidean subspaces with neither local connectedness nor compactness. [Juhász and van Mill](https://staff.fnwi.uva.nl/j.vanmill/papers/papers2005/jvm.pdf) · [Erdős’s 1982 formulation, p. 77](https://combinatorica.hu/~p_erdos/1982-33.pdf)
