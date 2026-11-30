# Order ideals of the divisibility poset through 40

For every n up to 40, the order-ideal lattice on 1 through n is Sperner. For n = 40 its largest rank consists of the 8,184,751 ideals containing 23 integers. The MathOverflow question reports verification through n = 15. This is a finite computational result; the question for arbitrary n remains open.

An order ideal is encoded by a bit mask, with rank equal to its population count. For each rank strictly below a chosen peak, we match every member upwards to a distinct ideal of the next rank. From each rank strictly above the peak we match every member downwards in the same way. Joining these matching edges yields disjoint inclusion chains, each of which meets the peak exactly once. Every antichain meets each chain at most once. Because the peak itself is an antichain, this proves equality of width and peak size.

The first verifier enumerates the raw ideals and checks saturation of every required matching by the Hopcroft–Karp algorithm through n = 32. The second uses automorphisms of the divisor poset. For each prime p above sqrt(n), its multiples form a block p,2p,...,floor(n/p)p. Two blocks with the same length can be exchanged under a poset automorphism: all remaining divisors of kp divide k. These independent permutations generate a product of symmetric groups. An ideal orbit is encoded by its intersections with the remaining integers and the multiset of local patterns in each group of blocks. Its multiplicity is the product of the corresponding multinomial coefficients.

For each consecutive pair of ranks, the orbit network has source capacities equal to the orbit sizes on the side to be saturated, target capacities equal to the neighboring orbit sizes, and edges exactly when some two representatives are comparable. The integer maximum flow saturates the source. To see why this certifies the matching in the original lattice, spread flow on each orbit-pair edge uniformly over all original edges in that orbit pair. Transitivity on each vertex orbit makes the induced vertex loads constant; hence this gives a fractional left-saturating matching with all target loads at most one. For each subset of left vertices, summing loads proves Hall's condition and gives the required integral matching. The raw and orbit computations overlap on n = 27 through 32.

Run the programs with a C++17 compiler using the commands below. The final argument to the compressed program requests all ranks. Source, output, and reproducibility suffice to audit the finite result. A Lean kernel certificate has not been produced.

    c++ -O3 -std=c++17 divisorwidth.cpp -o divisorwidth
    ./divisorwidth 1 32
    c++ -O3 -std=c++17 divisororbit.cpp -o divisororbit
    ./divisororbit 27 40 1

Original question: https://mathoverflow.net/questions/455518

An attempted strengthening has a small counterexample. At n = 8 the rank-4 level has nine ideals and the rank-5 level has ten. The rank-4 ideal {1,3,5,7} has precisely one upper neighbor, obtained by adding 2. Its relative shadow size is therefore 1/10, below its own relative size 1/9. The normalized matching property fails. An all-n argument using the orbit networks must seek ordinary saturation towards a peak, for which this singleton meets Hall's bound with equality.
