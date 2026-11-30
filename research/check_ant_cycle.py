"""Check the finite prefix and the eight-phase invariant for OEIS A326169."""

from collections import Counter, defaultdict

# An ant is a (cell, heading, male) triple. Headings run clockwise from north.
DIRECTIONS = ((0, 1), (1, 0), (0, -1), (-1, 0))
NAMES = "NESW"
ROWS = {
    (-3, 0): ("fS", True),
    (-3, 1): ("mN", False),
    (-2, 0): ("mS", False),
    (-2, 1): ("fN mS", False),
    (-2, 2): ("mN", False),
    (-1, 0): ("mS", True),
    (-1, 1): ("mS fN", False),
    (-1, 2): ("fN", True),
    (0, 0): ("fS", False),
    (0, 1): ("fN", True),
    (2, 4): ("fW", False),
    (2, 5): ("fW fS", True),
    (2, 6): ("mN", False),
    (3, 4): ("fE", True),
    (3, 5): ("mE mS", False),
    (3, 6): ("fN", True),
}
EARLY = [1, 53, 62, 65, 74, 100, 113, 114, 115, 116, 120, 123, 124, 126, 127,
         132, 138, 140, 141, 143, 145, 146, 147, 149, 150, 153, 154]


def advance(ants, black):
    moved = []
    for (x, y), heading, male in ants:
        heading = (heading + (-1 if (x, y) in black else 1)) % 4
        dx, dy = DIRECTIONS[heading]
        moved.append(((x + dx, y + dy), heading, male))
    return moved


def arrivals(ants):
    groups = defaultdict(lambda: [0, 0])
    for cell, _, male in ants:
        groups[cell][male] += 1
    return groups


def mates(ants):
    return any(min(counts) > 0 for counts in arrivals(ants).values())


def colony_step(ants, black, eggs):
    moved = advance(ants, black)
    groups = arrivals(moved)
    black = black ^ {cell for cell, _, _ in ants}
    for cell in list(eggs):
        if cell not in groups:
            moved.append((cell, 0, cell not in black))
            eggs[cell] -= 1
            if eggs[cell] == 0:
                del eggs[cell]
    for cell, counts in groups.items():
        if min(counts):
            eggs[cell] += min(counts)
    return moved, black, eggs


def main():
    ants, black, eggs = [((0, 0), 0, True), ((2, 0), 2, False)], set(), Counter()
    times = []
    for t in range(225):
        if mates(ants):
            times.append(t)
        if t < 224:
            ants, black, eggs = colony_step(ants, black, eggs)
    assert times == EARLY + list(range(156, 225))
    assert len(ants) == 673 and len(black) == 285

    marks = [(cell, NAMES.index(direction), sex == "m")
             for cell, (entries, _) in ROWS.items()
             for sex, direction in entries.split()]
    colors = {cell for cell, (_, dark) in ROWS.items() if dark}
    cells = set(ROWS)
    assert len(marks) == 20 and len(cells) == 16
    assert Counter(marks) <= Counter(ants)
    assert black & cells == colors

    initial = marks, colors
    for _ in range(8):
        assert {cell for cell, _, _ in marks} == cells
        assert mates(marks)
        marks, colors = advance(marks, colors), colors ^ cells
    assert (marks, colors) == initial
    print("Verified 27 early mating times, every mating time from 156 to 224, "
          "and an eight-step cycle with 20 marked ants on all 16 cells.")


if __name__ == "__main__":
    main()
