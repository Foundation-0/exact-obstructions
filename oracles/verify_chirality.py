"""Exact replay of the results on the permutations of five letters (ExactObstructions.Chirality).

Standard library only, exact arithmetic only. The Lean proofs do not use this file. It recomputes the
same facts by a different route: enumeration of all 120 permutations and the character table of the
symmetric group on five letters.
"""

from fractions import Fraction as Q
from itertools import permutations, product
import sys

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append(bool(ok))
    print(f"{'PASS' if ok else 'FAIL'} {name}" + (f": {detail}" if detail else ""))


# ---------------------------------------------------------------- matrices


def mul(a, b):
    cols = list(zip(*b))
    return [[sum((x * y for x, y in zip(r, c)), Q(0)) for c in cols] for r in a]


def tr(a):
    return [list(c) for c in zip(*a)]


def eye(n):
    return [[Q(int(i == j)) for j in range(n)] for i in range(n)]


def add(a, b, c=1):
    return [[x + c * y for x, y in zip(r, s)] for r, s in zip(a, b)]


def app(a, v):
    return [sum((x * y for x, y in zip(r, v)), Q(0)) for r in a]


def dot(u, v):
    return sum((x * y for x, y in zip(u, v)), Q(0))


def quad(a, v):
    return dot(v, app(a, v))


def eliminate(a):
    """Determinant and inverse by Gauss-Jordan elimination. The inverse is None if there is none."""
    n = len(a)
    m = [[Q(x) for x in r] + e for r, e in zip(a, eye(n))]
    d = Q(1)
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c] != 0), None)
        if p is None:
            return Q(0), None
        if p != c:
            m[c], m[p] = m[p], m[c]
            d = -d
        d *= m[c][c]
        m[c] = [x / m[c][c] for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return d, [r[n:] for r in m]


def det(a):
    return eliminate(a)[0]


def inv(a):
    return eliminate(a)[1]


def psd(a):
    """Exact test for a symmetric matrix, by repeated Schur complements."""
    m = [r[:] for r in a]
    while m:
        k = next((i for i in range(len(m)) if m[i][i] != 0), None)
        if k is None:
            return all(x == 0 for r in m for x in r)
        if m[k][k] < 0:
            return False
        rest = [i for i in range(len(m)) if i != k]
        m = [[m[i][j] - m[i][k] * m[k][j] / m[k][k] for j in rest] for i in rest]
    return True


# ---------------------------------------------------------------- part B

PERMS = list(permutations(range(5)))
INDEX = {p: i for i, p in enumerate(PERMS)}


def compose(g, h):
    return tuple(g[x] for x in h)


def parity(g):
    return (-1) ** sum(g[i] > g[j] for i in range(5) for j in range(i + 1, 5))


def imul(a, b):
    cols = list(zip(*b))
    return tuple(tuple(sum(x * y for x, y in zip(r, c)) for c in cols) for r in a)


def standard(g):
    return tuple(tuple(int(g[j] == i) - int(g[4] == i) for j in range(4)) for i in range(4))


def signed(g):
    return tuple(tuple(parity(g) * int(g[j] == i) for j in range(5)) for i in range(5))


def is_action(mats):
    return all(imul(mats[a], mats[b]) == mats[INDEX[compose(PERMS[a], PERMS[b])]] for a in range(120) for b in range(120))


def part_embeddings():
    std = [standard(g) for g in PERMS]
    gram = tuple(tuple(2 if i == j else 1 for j in range(4)) for i in range(4))
    check("four dimensional action, all products", is_action(std), "14400")
    check("it separates all permutations", len(set(std)) == 120)
    check("it preserves I + J", all(imul(zip(*m), imul(gram, m)) == gram for m in std))
    check("its determinant is the sign", all(det(m) == parity(g) for m, g in zip(std, PERMS)))
    sg = [signed(g) for g in PERMS]
    unit = tuple(tuple(int(i == j) for j in range(5)) for i in range(5))
    check("five dimensional action, all products", is_action(sg), "14400")
    check("it separates all permutations and is by rotations",
          len(set(sg)) == 120 and all(imul(zip(*m), m) == unit and det(m) == 1 for m in sg))


def reduce_mod(a, p):
    return tuple(tuple(x % p for x in row) for row in a)


def faithful_sl4(images, p):
    return (len(set(images)) == 120 and all(det(a) % p == 1 for a in images)
            and all(reduce_mod(imul(a, b), p) == images[INDEX[compose(g, h)]]
                    for g, a in zip(PERMS, images) for h, b in zip(PERMS, images)))


def part_fields():
    std = [standard(g) for g in PERMS]
    form = [[int(i == j) + 1 for j in range(4)] for i in range(4)]
    check("Gram determinant and radical", det(form) == 5 and
          all((all(x % 5 == 0 for x in app(form, v))) == (len(set(v)) == 1)
              for v in product(range(5), repeat=4)))
    check("characteristic two", faithful_sl4([reduce_mod(a, 2) for a in std], 2),
          "120 images, 14400 products, sign always one")
    c = tuple((i + 1) % 5 for i in range(5))
    f = tuple((2*i) % 5 for i in range(5))
    group = {tuple((a*i + b) % 5 for i in range(5)) for a in range(1, 5) for b in range(5)}
    check("characteristic three", len({reduce_mod(standard(g), 3) for g in group}) == 20
          and compose(f, c) == compose(c, compose(c, f)) and det(standard(f)) % 3 == 2
          and all(det(standard(g)) % 3 == parity(g) % 3 for g in PERMS))
    # Eliminate the fourth basis vector using b0 + b1 + b2 + b3 = 0.
    lifted = []
    for g, a in zip(PERMS, std):
        b = [[a[i][j] - a[3][j] for j in range(3)] + [0] for i in range(3)]
        lifted.append(reduce_mod(b + [[0, 0, 0, parity(g)]], 5))
    check("characteristic five", faithful_sl4(lifted, 5)
          and all(all(sum(row) % 5 == 1 for row in a) for a in std),
          "120 images, 14400 products, quotient plus sign")
    u = lifted[INDEX[c]]
    n = [[u[i][j] - int(i == j) for j in range(3)] for i in range(3)]
    n2 = imul(n, n)
    check("unipotent quotient", any(x % 5 for row in n2 for x in row)
          and all(x % 5 == 0 for row in imul(n, n2) for x in row))


def part_golden():
    """The orthonormal basis over Q(sqrt 5), with numbers stored as pairs."""

    def times(x, y):
        return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def gmul(a, b):
        out = []
        for r in a:
            row = []
            for c in zip(*b):
                parts = [times(x, y) for x, y in zip(r, c)]
                row.append((sum(p[0] for p in parts), sum(p[1] for p in parts)))
            out.append(row)
        return out

    basis = [[(Q(0), Q(1, 5)) if i == 4 else (Q(int(i == j)) - Q(1, 4), Q(-1, 20)) for j in range(4)] for i in range(5)]
    one = [[(Q(int(i == j)), Q(0)) for j in range(4)] for i in range(4)]
    ok = gmul(tr(basis), basis) == one
    images = set()
    for g in PERMS:
        moved = [None] * 5
        for j in range(5):
            moved[g[j]] = basis[j]
        m = gmul(tr(basis), moved)
        ok = ok and gmul(tr(m), m) == one
        images.add(tuple(map(tuple, m)))
    check("orthogonal four dimensional action over Q(sqrt 5)", ok and len(images) == 120)


def part_characters():
    """Every four dimensional representation over the complex numbers, by the character table."""
    fix = [sum(i == x for i, x in enumerate(g)) for g in PERMS]
    sq = [INDEX[compose(g, g)] for g in PERMS]
    chi = [f - 1 for f in fix]
    sgn = [parity(g) for g in PERMS]
    ext = [(c * c - chi[k]) // 2 for c, k in zip(chi, sq)]
    five = [(c * c + chi[k]) // 2 - 1 - c for c, k in zip(chi, sq)]
    table = [[1] * 120, sgn, chi, [a * b for a, b in zip(sgn, chi)], five, [a * b for a, b in zip(sgn, five)], ext]
    dots = [[sum(a * b for a, b in zip(x, y)) for y in table] for x in table]
    dims = [x[0] for x in table]
    check("character table", dots == [[120 * int(i == j) for j in range(7)] for i in range(7)] and sum(d * d for d in dims) == 120)
    swap = INDEX[(1, 0, 2, 3, 4)]
    kinds = keep = 0
    ok = True
    for mult in product(*(range(4 // d + 1) for d in dims)):
        if sum(m * d for m, d in zip(mult, dims)) != 4:
            continue
        kinds += 1
        trace = [sum(m * x[i] for m, x in zip(mult, table)) for i in range(120)]
        d = (-1) ** ((4 - trace[swap]) // 2)
        kills = all(trace[i] == 4 for i in range(120) if sgn[i] == 1)
        keep += d == 1
        ok = ok and (kills or d == -1)
    check("representations of dimension 4: determinant one implies trivial on A5", ok and (kinds, keep) == (7, 3), f"{kinds} types, {keep} with determinant one")


def main():
    for part in (part_embeddings, part_fields, part_golden, part_characters):
        part()
    print(f"{sum(RESULTS)} of {len(RESULTS)} checks passed")
    return 0 if all(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
