"""Exact replay of the certificates for signed 2-SAT (ExactObstructions.Sos2Sat).

Standard library only, rational arithmetic only. The Lean proofs do not use this file. It recomputes
the same facts by a different route: enumeration of all 2^n assignments of signs, an exact test for
positive semidefinite matrices by elimination, and the 2-CNF clauses of every edge.

Setting. A signed graph has edges (i, j, s) with s = +1 or -1; the edge asks for x_i x_j = s.
H holds the signs, M = I + H, and Z = sum_k w_k b_k b_k^T with w_k >= 0 vanishes off the diagonal
and the edges. For every x in {+1, -1}^n with k(x) frustrated edges,

    0 <= <Z, x x^T> = <Z, I + H> + 2 * sum_{edges} Z_ij (x_i x_j - s_ij),

so -<Z, I + H> <= 4 k(x) max |Z_e| and (-<Z, I + H>)^2 <= 8 k(x) ||Z_off||^2.
"""

from fractions import Fraction as F
from itertools import product
import sys

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append(bool(ok))
    print(f"{'PASS' if ok else 'FAIL'} {name}" + (f": {detail}" if detail else ""))


# ---------------------------------------------------------------- matrices


def gram(terms, n):
    """sum_k w_k b_k b_k^T for terms (w_k, b_k)."""
    z = [[F(0)] * n for _ in range(n)]
    for w, b in terms:
        for i in range(n):
            for j in range(n):
                z[i][j] += w * b[i] * b[j]
    return z


def is_psd(a):
    """Exact test for a symmetric matrix, by repeated Schur complements. Not symmetric: False."""
    n = len(a)
    if any(a[i][j] != a[j][i] for i in range(n) for j in range(n)):
        return False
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


def signs(n, edges):
    h = [[F(0)] * n for _ in range(n)]
    for i, j, s in edges:
        h[i][j] = h[j][i] = F(s)
    return h


def pairing(z, h):
    n = len(z)
    return sum((z[i][j] * (F(int(i == j)) + h[i][j]) for i in range(n) for j in range(n)), F(0))


def off_sq(z):
    n = len(z)
    return sum((z[i][j] ** 2 for i in range(n) for j in range(n) if i != j), F(0))


def off_max(z):
    n = len(z)
    return max(abs(z[i][j]) for i in range(n) for j in range(n) if i != j)


def supported(z, h):
    n = len(z)
    return all(z[i][j] == 0 for i in range(n) for j in range(n) if i != j and h[i][j] == 0)


def frustrated(edges, x):
    return sum(1 for i, j, s in edges if x[i] * x[j] != s)


def assignments(n):
    return product((1, -1), repeat=n)


def least(n, edges):
    return min(frustrated(edges, x) for x in assignments(n))


# ---------------------------------------------------------------- 2-CNF form


def violated(a, xi, c, xj):
    """1 if the clause (a x_i OR c x_j) is violated, from ((u + v - 1)^2 - 1) / 8."""
    sq = (a * xi + c * xj - 1) ** 2 - 1
    return sq // 8 if sq % 8 == 0 else None


def clauses(edges):
    """x_i x_j = s becomes (x_i OR -s x_j) and (-x_i OR s x_j)."""
    return [cl for i, j, s in edges for cl in ((i, 1, j, -s), (i, -1, j, s))]


def clause_count(cls, x):
    vals = [violated(a, x[i], c, x[j]) for i, a, j, c in cls]
    return None if None in vals else sum(vals)


# ---------------------------------------------------------------- one instance


def certify(name, n, edges, z, k_expected, enumerate_all=True):
    h = signs(n, edges)
    ip = pairing(z, h)
    o2 = off_sq(z)
    m = off_max(z)
    k = least(n, edges) if enumerate_all else k_expected
    check(f"{name}: Z is positive semidefinite and lives on the edges", is_psd(z) and supported(z, h))
    check(f"{name}: <Z, I + H> < 0", ip < 0, str(ip))
    check(f"{name}: least number of frustrated edges", k == k_expected, str(k))
    check(f"{name}: both bounds, Frobenius strict", F(k) * 8 * o2 > ip * ip and 4 * k * m >= -ip,
          f"L2 {ip * ip / (8 * o2)}, Linf {-ip / (4 * m)}")
    if enumerate_all:
        same = cs = cnf = True
        cls = clauses(edges)
        for x in assignments(n):
            kx = frustrated(edges, x)
            q = sum((z[i][j] * x[i] * x[j] for i in range(n) for j in range(n)), F(0))
            gap = 2 * sum((z[i][j] * (x[i] * x[j] - s) for i, j, s in edges), F(0))
            same &= q - ip == gap and q >= 0
            cs &= ip * ip < 8 * o2 * kx
            cnf &= clause_count(cls, x) == kx
        check(f"{name}: identity, strict bound and clause count for all {2 ** n} assignments",
              same and cs and cnf)
    return dict(ip=ip, o2=o2, m=m, k=k, ratio=ip * ip / (k * o2) if k else None, linf=-ip / (4 * m))


# ---------------------------------------------------------------- families


def book(t):
    """B_T: spine (0, 1) negative, pages (0, w), (1, w) positive; Z_T = sum_w (e0 + e1 - 2 e_w)^2."""
    n = t + 2
    edges = [(0, 1, -1)] + [e for w in range(2, n) for e in ((0, w, 1), (1, w, 1))]
    rows = [[F(1), F(1)] + [F(-2) if v == w else F(0) for v in range(2, n)] for w in range(2, n)]
    return n, edges, gram([(F(1), r) for r in rows], n)


def complete_negative(n):
    return n, [(i, j, -1) for i in range(n) for j in range(i + 1, n)], gram([(F(1), [F(1)] * n)], n)


def sharp_t(c):
    """The book size used in the Lean proof eight_is_sharp: T = floor(8C / (8 - C)) + 1 + 2."""
    y = 8 * c / (8 - c)
    return max(y.numerator // y.denominator + 1, 0) + 2


# ---------------------------------------------------------------- parts


def part_transfers():
    q = F(3, 4)
    c4 = [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 3, -1)]
    z4 = gram([(F(1), [q, F(-1), q, F(0)]), (F(1), [-q, F(0), q, F(-1)])], 4)
    s4 = certify("C4", 4, c4, z4, 1)
    check("C4 values", (s4["ip"], s4["linf"]) == (F(-7, 4), F(7, 12)))
    r = F(5, 6)
    c5 = [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (0, 4, -1)]
    z5 = gram([(4 * r * r - 1, [F(1), -2 * r, F(1), F(0), F(0)]),
               (F(1), [F(1), F(0), -(4 * r * r - 1), 2 * r, F(0)]),
               (2 * r, [F(1), F(0), F(0), F(-1), 2 * r])], 5)
    s5 = certify("C5", 5, c5, z5, 1)
    check("C5 values", (s5["ip"], s5["ratio"]) == (F(-445, 81), F(7921, 21924)))
    k3 = [[0, 1, -1], [-1, 0, 1], [1, -1, 0]]
    k33m = [(i, 3 + j, k3[i][j]) for i in range(3) for j in range(3) if i != j]
    k33m += [(0, 1, 1), (0, 2, 1), (1, 2, 1), (3, 4, 1), (3, 5, 1), (4, 5, 1)]
    for t in (F(3, 5), F(4, 7)):
        u1 = [3 * t, -3 * t, F(0), F(-1), F(-1), F(2)]
        u2 = [t, t, -2 * t, F(1), F(-1), F(0)]
        st = certify(f"K33 minus matching, t = {t}", 6, k33m, gram([(1 / (6 * t), u1), (1 / (2 * t), u2)], 6), 3)
        check(f"K33 minus matching, t = {t}: Linf bound is exact", st["linf"] == 3 and st["ip"] == -12)
    return z4, c4


def part_complete():
    for n, k in ((6, 6), (8, 12)):
        n, e, z = complete_negative(n)
        st = certify(f"K{n} negative", n, e, z, k)
        check(f"K{n} negative: Linf exact and ratio 4(n-2)/(n-1)",
              st["linf"] == k and st["m"] == 1 and st["ratio"] == F(4 * (n - 2), n - 1))


def part_book():
    for t in (1, 2, 3, 4, 8, 10):
        n, e, z = book(t)
        st = certify(f"B{t}", n, e, z, 1)
        check(f"B{t}: closed forms", st["ip"] == -4 * t and st["o2"] == 2 * t * (t + 8)
              and st["ratio"] == F(8 * t, t + 8) and (t < 2 or (st["m"] == t and st["linf"] == 1)))
    ok = True
    for t in (16, 64):
        n, e, z = book(t)
        ip, o2, m = pairing(z, signs(n, e)), off_sq(z), off_max(z)
        ok &= is_psd(z) and ip == -4 * t and o2 == 2 * t * (t + 8) and m == t
        ok &= frustrated(e, [1] * n) == 1 and ip * ip / o2 == F(8 * t, t + 8)
    check("B16 and B64: closed forms, x = 1 frustrates one edge", ok)
    check("B1000 ratio", F(8000, 1008) == F(500, 63) and F(793, 100) < F(500, 63) < 8)
    ok = True
    for c in (F(3), F(4), F(7), F(-5), F(0)):
        t = sharp_t(c)
        n, e, z = book(t)
        ip, o2 = pairing(z, signs(n, e)), off_sq(z)
        ok &= t >= 2 and c * o2 < ip * ip and c < F(8 * t, t + 8)
    for c in (F(79, 10), F(799, 100), F(7999, 1000)):
        t = sharp_t(c)
        ok &= t >= 2 and c * 2 * t * (t + 8) < 16 * t * t
    check("every tested constant below 8 fails on the book chosen in the proof", ok)


def part_controls(z4, c4):
    bad = gram([(F(1), [F(-1), F(-1), F(-1), F(0)]), (F(-1), [F(-1), F(-2), F(-1), F(0)])], 4)
    ip = pairing(bad, signs(4, c4))
    check("control: an indefinite Z is rejected and would break the bound",
          not is_psd(bad) and ip < 0 and ip * ip / (8 * off_sq(bad)) > 1)
    balanced = [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 3, 1)]
    check("control: a satisfiable graph has no certificate from this Z",
          least(4, balanced) == 0 and pairing(z4, signs(4, balanced)) >= 0)
    ratios = [F(8 * t, t + 8) for t in (8, 10, 64)]
    check("control: the constants 3, 4 and 7 fail on B8, B10 and B64",
          ratios[0] > 3 and ratios[1] > 4 and ratios[2] > 7 and ratios[2] < 8)
    leak = gram([(F(1), [F(1)] * 4)], 4)
    check("control: a Z on the non-edges is rejected", not supported(leak, signs(4, c4)))
    cls = clauses([(0, 1, 1), (1, 2, 1), (0, 2, -1)])
    cls[-1] = (0, -1, 2, 1)
    tri = [(0, 1, 1), (1, 2, 1), (0, 2, -1)]
    check("control: a wrong clause changes the count",
          any(clause_count(cls, x) != frustrated(tri, x) for x in assignments(3)))
    skew = [r[:] for r in z4]
    skew[0][1] += 1
    check("control: a matrix that is not symmetric is rejected", not is_psd(skew))


def main():
    z4, c4 = part_transfers()
    part_complete()
    part_book()
    part_controls(z4, c4)
    print(f"{sum(RESULTS)} of {len(RESULTS)} checks passed")
    return 0 if all(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
