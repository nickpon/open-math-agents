# An eight-step mating certificate for OEIS A326169

Use the competition coordinates, with the initial male at $(0,0)$ facing north and the female at $(2,0)$ facing south. Time zero denotes this initial state. At time 224 the following 20 ants occur in the colony. Directions are measured just before each move.

| Cell | Marked ants (sex and heading) | Initial color at time 224 |
| --- | --- | --- |
| $(-3,0)$ | female S | black |
| $(-3,1)$ | male N | white |
| $(-2,0)$ | male S | white |
| $(-2,1)$ | female N, male S | white |
| $(-2,2)$ | male N | white |
| $(-1,0)$ | male S | black |
| $(-1,1)$ | male S, female N | white |
| $(-1,2)$ | female N | black |
| $(0,0)$ | female S | white |
| $(0,1)$ | female N | black |
| $(2,4)$ | female W | white |
| $(2,5)$ | female W, female S | black |
| $(2,6)$ | male N | white |
| $(3,4)$ | female E | black |
| $(3,5)$ | male E, male S | white |
| $(3,6)$ | female N | black |

Call these 16 cells the marked cells. At every step all marked cells contain at least one marked ant. The rule flips each occupied cell once, so its next color is independent of every additional ant at that cell. The motion rule keeps every current ant and appends any newly hatched ants. Thus, whenever the actual colony contains the marked ants and agrees on marked-cell colors, the marked ants follow the same moves as if they were alone.

Starting from the table, move all marks one step with the prescribed turn and complement the marked-cell colors. In eight steps the ordered list of marked ants and the 16 colors returns to its initial value. Every marked ant stays in the table of cells, and every cell remains occupied at each phase. The following mixed-sex cells give one witness per phase.

| Time modulo 8, measured from 224 | Mixed-sex cell |
| --- | --- |
| 0 | $(-2,1)$ |
| 1 | $(2,5)$ |
| 2 | $(-1,1)$ |
| 3 | $(-1,1)$ |
| 4 | $(-2,1)$ |
| 5 | $(-1,1)$ |
| 6 | $(-1,1)$ |
| 7 | $(-1,1)$ |

Induction on time gives a mating pair at every time from 224 onward. Direct iteration of the given initial condition gives mating at every time from 156 through 223 inclusive. The complete list of mating times below 156 is

1, 53, 62, 65, 74, 100, 113, 114, 115, 116, 120, 123, 124, 126, 127, 132, 138, 140, 141, 143, 145, 146, 147, 149, 150, 153, 154.

There are 27 earlier terms. Hence the 28th term is 156 and term $n$ is $156+(n-28)=n+128$ for every $n\ge 28$.

The companion [Python verifier](check_ant_cycle.py) checks the initial 225 states and all eight phases directly using the rules in the [competition statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a326169.lean). An independent [earlier competition submission](https://github.com/lefttosolve2/open-math-agents/pull/159206) gives another persistent mating configuration.

The [complete Lean proof](oeis-a326169.lean) passed the competition’s pinned checker for the exact theorem. Its axioms are propext, Classical.choice and Quot.sound.
