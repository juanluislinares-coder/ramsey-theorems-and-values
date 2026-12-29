#!/usr/bin/env python3
"""Independent check of the 66 colorings behind R(B_a, B_b). No dependencies.

For each file listed in witnesses/books/indice.txt it (1) builds the red/blue coloring of the complete graph on 2(a+b) vertices
and counts the pages at every edge with bit masks of the full neighborhoods, and (2) evaluates the condition of
Theorem B1, C_P(j) + C_Q(j) <= 0 for every j != 0. The two answers must agree, and the identity of the sums is checked too.
It checks the lower bounds; the upper bounds are in the Lean files.
Exit code 0 if no coloring has a red B_a or a blue B_b, 1 otherwise."""
import pathlib
import sys

FOLDER = pathlib.Path(__file__).with_name("witnesses") / "books"


def read(path):
    rows = {}
    for line in path.read_text().splitlines():
        key, *values = line.split()
        if key in rows:
            raise SystemExit(f"INVALID: repeated line {key} in {path.name}")
        rows[key] = [int(v) for v in values]
    if list(rows) != ["a", "b", "m", "A", "B"]:
        raise SystemExit(f"INVALID: unexpected header in {path.name}")
    (a,), (b,), (m,) = rows["a"], rows["b"], rows["m"]
    red, cross = set(rows["A"]), set(rows["B"])
    if not 1 <= a <= b or m != a + b or path.name != f"a{a}_b{b}.txt":
        raise SystemExit(f"INVALID: wrong sizes in {path.name}")
    if not all(0 <= x < m for x in red | cross) or len(red) != len(rows["A"]) or len(cross) != len(rows["B"]):
        raise SystemExit(f"INVALID: residues out of range or repeated in {path.name}")
    if 0 in red or any((-x) % m not in red for x in red) or len(cross) != a:
        raise SystemExit(f"INVALID: need 0 not in A, A = -A and |B| = a in {path.name}")
    return a, b, m, red, cross


def graph(a, b, m, red, cross):
    size = 2 * m  # vertex i of block 1 is i, vertex i of block 2 is m + i

    def is_red(p, q):
        if p < m and q < m:
            return (q - p) % m in red
        if p >= m and q >= m:
            return (q - p) % m not in red
        return ((q - m - p) if p < m else (p - m - q)) % m in cross

    mask = {True: [0] * size, False: [0] * size}
    for p in range(size):
        for q in range(size):
            if p != q:
                mask[is_red(p, q)][p] |= 1 << q
    edges, largest = 0, {True: 0, False: 0}
    for p in range(size):
        for q in range(p + 1, size):
            color = bool(mask[True][p] >> q & 1)
            if color != bool(mask[True][q] >> p & 1):
                raise SystemExit("INVALID: the coloring is not symmetric")
            edges += 1
            largest[color] = max(largest[color], (mask[color][p] & mask[color][q]).bit_count())
    if edges != m * (size - 1):
        raise SystemExit("INVALID: wrong number of edges")
    return largest[True] <= a - 1 and largest[False] <= b - 1, edges, largest


def criterion(a, b, m, red, cross):
    d, r = b - a, 2 * len(red) - m + 1
    p = [r] + [1 if j in red else -1 for j in range(1, m)]
    q = [1 if j in cross else -1 for j in range(m)]
    c = [sum(p[i] * p[(i + j) % m] + q[i] * q[(i + j) % m] for i in range(m)) for j in range(1, m)]
    if sum(c) != d * d + 3 * r * r - (2 * (a + b) - 1):
        raise SystemExit("INVALID: the identity of the sums fails")
    return max(c) <= 0, -sum(c) // 4


def main():
    names = (FOLDER / "indice.txt").read_text().split()
    if len(names) != 66 or len(set(names)) != 66:
        raise SystemExit("INVALID: the index must list 66 files")
    good = total = 0
    for name in names:
        case = read(FOLDER / name)
        a, b = case[:2]
        ok, edges, largest = graph(*case)
        rule, slack = criterion(*case)
        if ok != rule:
            raise SystemExit(f"INVALID: the count and the condition disagree in {name}")
        good += ok
        total += edges
        print(f"a={a} b={b} edges={edges} largest_red_book={largest[True]} largest_blue_book={largest[False]} U={slack} "
              + (f"VALID: R(B_{a}, B_{b}) >= {2 * (a + b) + 1}" if ok else "INVALID"))
    print(f"{good} of {len(names)} valid, {total} edges examined")
    return 0 if good == len(names) else 1


if __name__ == "__main__":
    sys.exit(main())
