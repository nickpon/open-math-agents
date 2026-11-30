# A connected unavoidable interval suffices for Erdős 910(i)

In a Euclidean subspace Z, let K(a,b) consist of the points belonging to every connected subset of Z containing a and b. For distinct a and b, if K(a,b) is connected, every Euclidean set containing Z satisfies Erdős 910(i).

Indeed, deleting any point p of K(a,b) other than a or b disconnects K(a,b). Otherwise the punctured set is a connected subset of Z containing a and b that misses p. The noncut locus of K(a,b) is therefore finite. The finite-noncut-point theorem produces the required pair of homeomorphism types. Points and subspaces in this argument carry their original Euclidean topology.

One sufficient test only examines subintervals inside this particular K(a,b). Suppose every K(x,y) for x,y in K(a,b) is compact. Suppose also that for each distinct x,y in K(a,b), removing some third point separates x and y into two relatively open sides of the puncture in Z. Then K(a,b) is connected when Z is connected.

To see this, assume that K(a,b) has a separation by two closed sets. Consider the intervals K(x,y) whose endpoints lie on opposite sides. A decreasing chain of these compact intervals meets each closed side in the limit. Taking one point from each intersection gives a smaller crossing interval contained in every member of the chain. Zorn's lemma yields a minimal crossing interval. A point separating its two endpoints belongs to that interval; replacing the endpoint on its side by this separator yields a proper crossing subinterval. This contradicts minimality. Local connectedness of Z plays no role in the test.

[Lean proof](Erdos910OneInterval.lean) · [Finite noncut points](Erdos910FiniteCut.lean)
