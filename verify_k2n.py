#!/usr/bin/env python3
"""Independent check of the colorings behind R(K_{2,n}, K_{2,n}) = 4n-3. No dependencies.

It builds every coloring of 4(n-1) vertices from scratch (from the short files in witnesses/k2n, or from the formula) and
counts, for every pair of vertices, the common red and the common blue neighbors: none may exceed n-1. It then looks for a
prime p = 3 (mod 4) that divides 4n-3 exactly once, which gives the upper bound R <= 4n-3 (theorem `upper` in Lean).
Exit code 0 if everything holds. The largest case has 3044 vertices."""
import multiprocessing
import pathlib
import sys

FOLDER = pathlib.Path(__file__).with_name("witnesses") / "k2n"


def factors(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


class Field:
    """Finite field of p^e elements; the element sum c_i x^i is the integer sum c_i p^i."""

    def __init__(self, q):
        ((self.p, self.e),) = factors(q).items()
        self.q, p, e = q, self.p, self.e
        self.digits = [[x // p**i % p for i in range(e)] for x in range(q)]
        self.squares = None
        for low in range(q):  # x^e = -(low polynomial): take the first modulus for which every nonzero element divides 1
            self.mod = [-c % p for c in self.digits[low]]
            if e == 1 or self.is_field():
                break
        self.squares = {self.mul(x, x) for x in range(1, q)}
        if len(self.squares) != (q - 1) // 2:
            raise ValueError("INVALID: not a field")

    def mul(self, x, y):
        p, e = self.p, self.e
        if e == 1:
            return x * y % p
        r = [0] * (2 * e - 1)
        for i, a in enumerate(self.digits[x]):
            for j, b in enumerate(self.digits[y]):
                r[i + j] += a * b
        for k in range(2 * e - 2, e - 1, -1):
            for i in range(e):
                r[k - e + i] += r[k] * self.mod[i]
            r[k] = 0
        return sum(r[i] % p * p**i for i in range(e))

    def is_field(self):
        return all(self.mul(x, y) for x in range(1, self.q) for y in range(x, self.q))

    def sub(self, x, y):
        return sum((a - b) % self.p * self.p**i for i, (a, b) in enumerate(zip(self.digits[x], self.digits[y])))

    def chi(self, x):
        return 0 if x == 0 else 1 if x in self.squares else -1

    def paley(self):
        """Q[i][j] = chi(j - i)."""
        c = [self.chi(x) for x in range(self.q)]
        if self.e == 1:
            return [[c[(j - i) % self.q] for j in range(self.q)] for i in range(self.q)]
        return [[c[self.sub(j, i)] for j in range(self.q)] for i in range(self.q)]


def eye(k, s=1):
    return [[s if i == j else 0 for j in range(k)] for i in range(k)]


def add(*ms):
    return [[sum(t) for t in zip(*rows)] for rows in zip(*ms)]


def neg(m):
    return [[-x for x in r] for r in m]


def tr(m):
    return [list(c) for c in zip(*m)]


def blocks(rows):
    return [sum((m[i] for m in line), []) for line in rows for i in range(len(line[0]))]


def base_pair(q):
    """Skew and symmetric Hadamard matrices of order q+1, q = 3 (mod 4) a prime power."""
    f = Field(q)
    pal = f.paley()
    skew = [[1] * (q + 1)] + [[-1] + [x + (i == j) for j, x in enumerate(r)] for i, r in enumerate(pal)]
    minus = [f.sub(0, j) for j in range(q)]
    sym = [[1] * (q + 1)] + [[1] + [pal[i][minus[j]] - (i == minus[j]) for j in range(q)] for i in range(q)]
    return skew, sym


def double(pair):
    h, s = pair
    return blocks([[h, h], [neg(tr(h)), tr(h)]]), blocks([[s, s], [s, neg(s)]])


def two_block_matrix(u, v):
    p, m = add(u, v), add(u, neg(v))
    return blocks([[p, m], [m, p]])


def from_pair(pair):
    h, s = pair
    n = len(h)
    for i in range(n):
        for j in range(n):
            if h[i][j] + h[j][i] != 2 * (i == j) or s[i][j] != s[j][i]:
                raise ValueError("INVALID: not a skew and a symmetric matrix")
    d = [1] + h[0][1:]
    psi = [[d[i] * h[i][j] * d[j] - (i == j) for j in range(1, n)] for i in range(1, n)]
    if s[0][0] < 0:
        s = neg(s)
    e = [[s[i][0] * s[i][j] * s[0][j] for j in range(1, n)] for i in range(1, n)]
    k = n - 1
    zero = eye(k, 0)
    return two_block_matrix(blocks([[zero, psi], [neg(psi), zero]]), blocks([[e, eye(k)], [eye(k), neg(e)]]))


def hadamard(m):
    if m <= 2:
        return [[1]] if m == 1 else [[1, 1], [1, -1]]
    q = m // 2 - 1
    if len(factors(m - 1)) == 1 and m % 4 == 0:
        return base_pair(m - 1)[0]
    if q > 1 and len(factors(q)) == 1 and q % 4 == 1:
        c = [[0] + [1] * q] + [[1] + r for r in Field(q).paley()]
        return blocks([[add(c, eye(q + 1)), add(c, eye(q + 1, -1))], [add(c, eye(q + 1, -1)), add(neg(c), eye(q + 1, -1))]])
    h = hadamard(m // 2)
    return blocks([[h, h], [h, neg(h)]])


def brouwer(q):
    """Brouwer's design (1983) with 2q^2+2q+1 points, q an odd prime: matrix of 0 and 1."""
    b = [[0] + [1] * q] + [[1 if q % 4 == 1 else -1] + r for r in Field(q).paley()]
    h = hadamard(2 * q + 2)
    h = [[x * y for x, y in zip(r, h[0])] for r in h]
    d = sorted(([(r[0] * x + 1) // 2 for x in r[1:]] for r in h[1:]), key=lambda r: -r[0])
    e, a = [r[1:] for r in d[:q]], [r[1:] for r in d[q:]]
    lines = [lambda x, y, m=m: (y - m * x) % q for m in range(q)] + [lambda x, y: x]
    points = [(x, y) for x in range(q) for y in range(q)]
    top = [[1] + sum((e[g(x, y)] for g in lines), []) for x, y in points]
    piece = {1: a, -1: [[1 - x for x in r] for r in a], 0: [[0] * (2 * q) for _ in a]}
    return top + [[0] + r for r in blocks([[piece[x] for x in r] for r in b])]


def from_design(s):
    k = 2 * s * s + 2 * s + 1
    f = [[1 - 2 * x for x in r] for r in brouwer(s)]
    if len(f) != k or any(len(r) != k for r in f):
        raise ValueError("INVALID: wrong size of the design")
    p, zero = Field(k).paley(), eye(k, 0)
    return two_block_matrix(blocks([[p, zero], [zero, neg(p)]]), blocks([[eye(k), f], [tr(f), eye(k, -1)]]))


def from_file(path):
    lines = path.read_text().split("\n")
    kind, n = lines[0].split()[1], int(lines[1].split()[1])
    body = [x.split() for x in lines[2:] if x]
    if kind == "matrix":
        return n, [int(x[0], 16) for x in body]
    if kind == "hadamard_pair":
        rows = {c: [[-1 if int(x, 16) >> j & 1 else 1 for j in range(n)] for d, x in body if d == c] for c in "HS"}
        return n, from_pair((rows["H"], rows["S"]))
    m, sets = int(body[0][1]), {x[0]: set(map(int, x[1:])) for x in body[1:]}
    if kind == "two_blocks":
        a, b = sets["A"], sets["B"]
        return n, [[1 if ((j - i) % m in a if u == v == 0 else (j - i) % m not in a and i != j if u == v else ((j - i) if u < v else (i - j)) % m in b)
                    else -1 for v in (0, 1) for j in range(m)] for u in (0, 1) for i in range(m)]
    a, b, d = (lambda x, t=sets[c]: -1 if x % m in t else 1 for c in "ABD")
    f = [[lambda i, x: -a(x - i), lambda i, x: b(-i - x), lambda i, x: b(-i - x), lambda i, x: d(-i - x)],
         [lambda i, x: b(-i - x), lambda i, x: d(x + i), lambda i, x: a(x - i), lambda i, x: -b(x + i)],
         [lambda i, x: b(-i - x), lambda i, x: a(x - i), lambda i, x: -d(x + i), lambda i, x: b(x + i)],
         [lambda i, x: d(-i - x), lambda i, x: -b(x + i), lambda i, x: b(x + i), lambda i, x: a(x - i)]]
    edge = [[1, -1, 1, -1], [-1, 1, -1, 1], [1, -1, -1, 1], [-1, 1, 1, -1]]
    t = [1, 1, -1, -1]
    top = [[t[i] * t[j] for j in range(4)] + [edge[r][i] for r in range(4) for _ in range(m)] for i in range(4)]
    return n, top + [edge[r] + [f[r][z](i, x) for z in range(4) for x in range(m)] for r in range(4) for i in range(m)]


def check(case):
    kind, x = case
    if kind == "file":
        n, m = from_file(FOLDER / x)
        how = "file " + x
    elif kind == "design":
        n, m, how = 2 * x * x + 2 * x + 2, from_design(x), f"design, s={x}"
    else:
        q, i = x
        pair = base_pair(q)
        for _ in range(i):
            pair = double(pair)
        n, m, how = 2**i * (q + 1), from_pair(pair), f"formula, 2^{i}({q}+1)"
    size = 4 * (n - 1)
    if isinstance(m[0], int):
        red = m
    else:
        if len(m) != size or any(len(r) != size or not set(r) <= {1, -1} for r in m):
            raise ValueError(f"INVALID: not a sign matrix for n={n}")
        red = [int("".join("1" if x > 0 else "0" for x in reversed(r)), 2) & ~(1 << i) for i, r in enumerate(m)]
    full = (1 << size) - 1
    if len(red) != size or any(r & ~full or r >> i & 1 for i, r in enumerate(red)):
        raise ValueError(f"INVALID: wrong size for n={n}")
    columns = [int("".join(c), 2) for c in zip(*(format(r, f"0{size}b") for r in reversed(red)))][::-1]
    if columns != red:
        raise ValueError(f"INVALID: the coloring is not symmetric for n={n}")
    blue = [full & ~r & ~(1 << i) for i, r in enumerate(red)]
    top = [max((c[i] & c[j]).bit_count() for i in range(size) for j in range(i)) for c in (red, blue)]
    v = 4 * n - 3
    p = min((p for p, e in factors(v).items() if p % 4 == 3 and e == 1), default=None)
    ok = max(top) <= n - 1 and p is not None
    return n, ok, f"n={n} vertices={size} common_red={top[0]} common_blue={top[1]} limit={n - 1} prime={p} ({how}) " + (
        f"VALID: R(K_2,{n}; K_2,{n}) = {v}" if ok else "INVALID")


def formula_cases():
    out = []
    for n in range(32, 401, 4):
        if any(p % 4 == 3 and e == 1 for p, e in factors(4 * n - 3).items()):
            for i in range(9):
                q = n // 2**i - 1
                if n % 2**i == 0 and q % 4 == 3 and len(factors(q)) == 1:
                    out.append(("formula", (q, i)))
                    break
    return out


def main():
    files = sorted(p.name for p in FOLDER.glob("n*.txt"))
    if files != ["n34.txt", "n36.txt", "n42.txt", "n54.txt", "n76.txt", "n78.txt"]:
        raise ValueError("INVALID: unexpected list of files")
    cases = [("design", s) for s in (19, 17, 7)] + formula_cases()[::-1] + [("file", f) for f in files]
    with multiprocessing.Pool(min(4, multiprocessing.cpu_count())) as pool:
        out = sorted(pool.imap_unordered(check, cases, chunksize=1))
    for _, _, line in out:
        print(line)
    good = sum(ok for _, ok, _ in out)
    print(f"{good} of {len(cases)} valid")
    return 0 if good == len(cases) == 33 else 1


if __name__ == "__main__":
    sys.exit(main())
