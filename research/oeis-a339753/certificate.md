# The 494th English letter-count coincidence

With the American number names used in OEIS A339753, the 494th positive integer whose name contains the nth occurrence of at least one letter is 1,001,001,001,001,998. The witnessing letter is a. The direct computation reproduces all 493 previously tabulated indices.

For a letter c, let B_c(n) be its total number of occurrences in the names for the integers from zero to n−1, assigning the empty name to zero. A letter witnesses n exactly when B_c(n) < n ≤ B_c(n+1).

Name each integer in groups of three digits. At group position j put p=1000^j and let w(d) count the letter in the name of group d, with its scale word appended for d>0. Put H(k)=∑_{0≤d<k} w(d). The contribution of this position to B_c(n), writing q=⌊n/p⌋ and d=q mod 1000, is

    p*(⌊q/1000⌋*H(1000) + H(d)) + (n mod p)*w(d).

Each group occurs for p successive integers and repeats after 1000 groups, proving the formula. Sum it over the six positions from units through quadrillions.

An interval [a,b) contains no witness if B_c(a) ≥ b−1 or B_c(b) < a. Both exclusions follow from monotonicity. Otherwise bisect the interval and repeat until singleton leaves; on each singleton directly test the two inequalities. Exhausting [1,1001001001001999) for each letter and taking the union gives exactly 494 indices. The last two before the conjectured term are 79,998,399,997 and 79,998,399,998. Before the target name, the letter a has occurred exactly 1,001,001,001,001,996 times. Its two appearances in the target name’s “quadrillion” and “thousand” make the second one the required occurrence.

The Lean proof replaces three of the searches by short counting arguments. For each scale position p, let S_p(n) count the integers below n whose base-1000 digit at position p is nonzero. When n and p are at least two, S_p(n) ≤ n−2 because zero and one both have digit zero there. Within the spelling convention of the statement, b appears only in “billion” and m only in “million”, so neither letter witnesses any positive integer in the range. The letter a appears only in “thousand” and “quadrillion”. Up to the target t, the second contribution is max(0,n−10¹⁵). For n < t, monotonicity and S_1000(t) = 999,999,999,999,998 bound the first contribution at n+1, giving B_a(n+1) < n above 10¹⁵. Below that threshold the preceding S_p bound suffices. At t the explicit prefix counts give B_a(t) = t−2 and B_a(t+1) = t.

The numerical conjecture and the earlier 493 terms are recorded in [OEIS A339753](https://oeis.org/A339753). The proof targets the English-spelling definition in [statement pull request 119019](https://github.com/lefttosolve2/open-math-agents/pull/119019).
