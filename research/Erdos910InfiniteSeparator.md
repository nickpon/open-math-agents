# Countably infinite compact separators

Let $X$ be a nondegenerate connected subspace of a finite-dimensional Euclidean space. Suppose every nondegenerate connected subset of $X$ is homeomorphic to $X$, and $X$ has strictly fewer than continuum many cut points. Then every uncountable compact $K\subseteq X$ contains a countably infinite compact separator $S$ such that deleting any finite subset of $S$ leaves $X$ connected. The separator can avoid any prescribed countable subset of $X$.

Fix a countable dense set $P$ enlarged by the points to avoid. The [thin-set selection theorem](Erdos910CutPoints.lean) supplies $L\subseteq K\setminus P$ of cardinality continuum whose closed subsets are countable. By the Teichmüller–Tukey lemma, take a maximal $H\subseteq L$ for which the complement of each finite subset of $H$ is connected. The condition has finite character. All complements of subsets of $L$ are dense.

If $X\setminus H$ were connected it would be a copy of $X$. Every $x\in L\setminus H$ would cut this copy. Indeed, if deleting $H\cup\{x\}$ preserved connectedness, then the complement of each finite subset of $H\cup\{x\}$ would contain that dense connected complement, and hence be connected. This contradicts maximality. The bound on the number of cuts would now give $|L\setminus H|<\mathfrak c$ and therefore $|H|=\mathfrak c$. Adjoining arbitrary subsets of $H$ to its dense connected complement would give $2^{\mathfrak c}$ different connected subspaces. At most $\mathfrak c$ can be copies of $X$, since continuous maps out of $X$ are determined by a countable dense set.

Thus $X\setminus H$ is disconnected. Its two disjoint relatively open sides extend to disjoint open subsets of $X$, because $X\setminus H$ is dense. Their closed complement $S$ lies in $H$ and separates $X$. The set $S$ is compact as a closed subset of $K$ and countable by the choice of $L$. Each finite subset of $S$ has connected complement by maximality's defining property, so $S$ is infinite.

The [kernel-checked proof](Erdos910InfiniteSeparator.lean) and its [axiom audit](AuditInfinite.log) use only the usual three Lean axioms.
