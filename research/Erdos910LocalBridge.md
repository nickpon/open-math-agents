# Connected im kleinen at points of an uncountable compact set

Suppose a nondegenerate connected Euclidean subspace $X$ has countably many cut points and contains an uncountable compact set $K$. If each point of $K$ has a connected neighborhood inside every neighborhood, then $X$ has a nondegenerate connected subspace of a different homeomorphism type. The connected neighborhoods in this hypothesis may be nonopen. The ambient space may be incomplete.

Suppose to the contrary that all nondegenerate connected subsets are copies of $X$. Fix a countable basis and a countable dense set $D$. For each basic open $U$ and each $d\in D\cap U$, include all cut points of the connected component of $d$ in $U$ in a set $P$. Each component contributes countably many, as a nontrivial component is a copy of $X$. Since the choices of $U,d$ are countable, $P$ is countable.

Find a countably infinite compact separator $S\subseteq K$ disjoint from $P\cup D$ using the [compact separator theorem](Erdos910InfiniteSeparator.lean). Separate $X\setminus S$ into nonempty disjoint open sets $U,V$. Their closures cover $X$ because $D$ is dense. By connectedness their common boundary $F=\overline U\cap\overline V$ is nonempty. It is closed and contained in the countable compact set $S$, so $F$ has a relatively isolated point $z$. Otherwise $F$ would be a nonempty perfect compact metric space and contain a Cantor set.

Take a neighborhood $W$ of $z$ meeting $F$ only at $z$. Every neighborhood $C\subset W$ of $z$ meets both $U$ and $V$. Removing $z$ separates $C$ into the parts outside $\overline U$ and outside $\overline V$. Take now a basic open $B$ with $z\in B\subset W$. The hypothesis gives a connected neighborhood of $z$ in $B$. Consequently the component of $z$ in $B$ contains a neighborhood of $z$ and contains a point of $D$. It therefore contributed its cuts to $P$. Removing $z$ disconnects this component. This places $z$ in both $P$ and $S$, a contradiction.

The declarations for the local separation, the countable collection of component cuts, and the final Euclidean theorem are in [the Lean module](Erdos910LocalBridge.lean).
