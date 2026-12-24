"""Exact replay of the measurement results (ExactObstructions.SchurEig).

Standard library only, rational arithmetic only. The Lean proofs do not use this file. It recomputes
the same facts by a different route: Gaussian elimination and exact sweeps over many settings.
"""

from fractions import Fraction as Q
from itertools import product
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


# ---------------------------------------------------------------- part A


def downdate(s, a, noise):
    v = app(s, a)
    g = dot(a, v) + noise
    return [[s[i][j] - v[i] * v[j] / g for j in range(len(a))] for i in range(len(a))]


def split(full, d):
    r, k = range(d), range(d, len(full))
    xx = [[full[i][j] for j in r] for i in r]
    xy = [[full[i][j] for j in k] for i in r]
    yy = [[full[i][j] for j in k] for i in k]
    return xx, xy, yy


def signal_cond(xx, xy, yy):
    b = mul(mul(xy, inv(yy)), tr(xy))
    return b, add(xx, b, -1)


def score(b, c, noise, a):
    return quad(b, a) / (quad(c, a) + noise * dot(a, a))


FACTOR = [[2, 1, 0, 3, 1], [1, 2, 1, -2, 2], [0, 1, 2, 1, -3], [1, 0, 0, 1, 0], [0, 1, 0, 0, 1]]
PROBES = [([1, -1, 2], Q(1, 2)), ([2, 1, -1], Q(1, 3)), ([-1, 3, 1], Q(2, 5))]
CUMULATIVE = Q(2648306, 8281)


def part_chain():
    f = [[Q(x) for x in r] for r in FACTOR]
    joint = mul(f, tr(f))
    xx, xy, yy = split(joint, 3)
    _, c0 = signal_cond(xx, xy, yy)
    p, q, prod, same = xx, c0, Q(1), True
    for a, s in PROBES:
        a = [Q(x) for x in a]
        prod *= (quad(p, a) + s) / (quad(q, a) + s)
        joint = downdate(joint, a + [Q(0), Q(0)], s)
        p, q = downdate(p, a, s), downdate(q, a, s)
        jx, jxy, jy = split(joint, 3)
        same = same and jx == p and signal_cond(jx, jxy, jy)[1] == q
    check("separate updates equal the joint update after each of 3 steps", same)
    check("product of 1 + S", prod == CUMULATIVE, str(prod))
    check("ratio of target determinants", det(yy) / det(split(joint, 3)[2]) == CUMULATIVE)
    rows = [[Q(x) for x in a] for a, _ in PROBES]
    noise = [[PROBES[i][1] if i == j else Q(0) for j in range(3)] for i in range(3)]
    batch = [det(add(noise, mul(mul(rows, m), tr(rows)))) for m in (xx, c0)]
    check("ratio of batch determinants", batch[0] / batch[1] == CUMULATIVE)


GRID = list(product([Q(1), Q(4, 5), Q(2), Q(-3, 7)], [Q(1), Q(10), Q(50)], [Q(1, 10), Q(1, 4), Q(3)]))
SWEEP = [[Q(1), Q(k, 7)] for k in range(-28, 29)] + [[Q(0), Q(1)]]


def nuisance(rho, m):
    f = [[Q(1), rho * m], [Q(0), m]]
    xx = mul(f, tr(f))
    y = signal_cond(xx, [[f[0][0]], [f[1][0]]], [[Q(1)]])
    u = signal_cond(xx, [[f[0][1]], [f[1][1]]], [[Q(1)]])
    return xx, y, u


def best(rho, m, h):
    return [h + m * m, -rho * m * m]


def part_nuisance():
    ok = dict(best=True, top=True, naive=True, loading=True, second=True, floor=True, swap=True, top_u=True)
    for rho, m, s in GRID:
        _, (b, c), (bu, cu) = nuisance(rho, m)
        top = score(b, c, s, best(rho, m, s))
        ok["best"] &= top == (s + m**2) / (s * (s + m**2 * (1 + rho**2)))
        ok["top"] &= all(score(b, c, s, a) <= top for a in SWEEP)
        ok["naive"] &= score(b, c, s, [Q(1), Q(0)]) == 1 / (rho**2 * m**2 + s)
        w = 1 + rho**2
        ok["loading"] &= score(b, c, s, [rho, Q(1)]) == rho**2 / (m**2 * w**2 + s * w)
        ok["second"] &= score(b, c, s, [Q(0), Q(1)]) == 0
        ok["floor"] &= top >= 1 / (w * s)
        p1, p2 = [Q(1), -rho], [Q(0), Q(1)]
        ok["swap"] &= score(b, c, s, p1) > 0 == score(bu, cu, s, p1)
        ok["swap"] &= score(bu, cu, s, p2) > 0 == score(b, c, s, p2)
        ubest = score(bu, cu, s, [rho * s, 1 + s])
        ok["top_u"] &= ubest == rho**2 * m**2 / (1 + s) + m**2 / s
        ok["top_u"] &= all(score(bu, cu, s, a) <= ubest for a in SWEEP)
    n = len(GRID)
    check("whitened probe, closed form", ok["best"], f"{n} settings")
    check("whitened probe beats every probe of the sweep", ok["top"], f"{n * len(SWEEP)} comparisons")
    check("naive probe, closed form", ok["naive"])
    check("loading direction, closed form", ok["loading"])
    check("second sensor alone scores zero", ok["second"])
    check("lower bound without M", ok["floor"])
    check("exchange of target and disturbance reverses both probes", ok["swap"])
    check("best probe for the disturbance", ok["top_u"])
    one, two = (Q(1), Q(10), Q(1, 10)), (Q(2), Q(50), Q(1, 4))
    vals = []
    for rho, m, s in (one, two):
        _, (b, c), _ = nuisance(rho, m)
        t = score(b, c, s, best(rho, m, s))
        vals += [t / score(b, c, s, [Q(1), Q(0)]), t / score(b, c, s, [rho, Q(1)])]
    want = [Q(1002001, 2001), Q(2002), Q(400050001, 50001)]
    check("exact gains", vals[:3] == want, ", ".join(map(str, vals[:3])))


def part_invariance():
    f = [[Q(x) for x in r] for r in FACTOR]
    xx, xy, yy = split(mul(f, tr(f)), 3)
    b, c = signal_cond(xx, xy, yy)
    t = [[Q(3), Q(-2)], [Q(1), Q(5)]]
    check("invertible change of target", signal_cond(xx, mul(xy, tr(t)), mul(mul(t, yy), tr(t))) == (b, c))
    r = [[Q(1, 3), Q(2, 3), Q(2, 3)], [Q(2, 3), Q(1, 3), Q(-2, 3)], [Q(2, 3), Q(-2, 3), Q(1, 3)]]

    def moved(q):
        b2, c2 = signal_cond(mul(mul(q, xx), tr(q)), mul(q, xy), yy)
        return all(score(b2, c2, s, app(q, [Q(x) for x in a])) == score(b, c, s, [Q(x) for x in a]) for a, s in PROBES)

    check("orthogonal change of the sensors", mul(r, tr(r)) == eye(3) and moved(r))
    check("stretching a sensor does change scores", not moved([[Q(1), Q(0), Q(0)], [Q(0), Q(2), Q(0)], [Q(0), Q(0), Q(1)]]))


def loss(rho, m, s, h):
    _, (b, c), _ = nuisance(rho, m)
    return 1 - score(b, c, s, best(rho, m, h)) / score(b, c, s, best(rho, m, s))


def part_noise():
    form = safe = mono = far = half = True
    for rho, m, s in GRID:
        prev = None
        for k in (Q(0), Q(1, 100), Q(1, 2), Q(1), Q(2), Q(10), Q(1000), Q(10**5)):
            h = k * s
            v = loss(rho, m, s, h)
            d = rho**2 * m**2 * h**2 + s * ((h + m**2) ** 2 + rho**2 * m**4)
            form &= v == rho**2 * m**4 * (h - s) ** 2 / ((s + m**2) * d)
            if h <= s:
                safe &= v <= rho**2 * s / ((1 + rho**2) * m**2)
            else:
                mono &= prev is None or prev <= v
                prev = v
            if h >= m**2:
                far &= 1 - v <= 4 * (1 + rho**2) * s / (rho**2 * m**2)
    # settings in which the scale h = M sigma sqrt((1 + rho^2)/rho^2) is rational
    for m, sigma in product([Q(1), Q(10), Q(40)], [Q(1, 10), Q(1), Q(5)]):
        half &= loss(Q(3, 4), m, sigma**2, m * sigma * Q(5, 3)) < Q(1, 2)
    check("loss from a wrong noise level, closed form", form)
    check("bound for too small a noise level", safe)
    check("loss grows above the true level", mono)
    check("bound far above the true level", far)
    check("less than half is lost at the scale", half)
    at = [loss(Q(1), Q(10), Q(1, 10), h) for h in (Q(1, 1000), Q(1), Q(10), Q(1000))]
    want = [Q(27000000, 55152069427), Q(270000, 7074067), Q(2700, 3367), Q(275427, 276094)]
    check("exact losses", at == want, ", ".join(map(str, at)))


def value(r1, r2, s, c, a):
    r = [r1, r2]
    b = [[x * y for y in r] for x in r]
    cond = add([[Q(1), c], [c, Q(1)]], b, -1)
    return score(b, cond, s, a)


def frame(lo, hi, n=48):
    return [lo + (hi - lo) * Q(k, n) for k in range(n + 1)]


def part_minimax():
    r1, r2, s = Q(4, 5), Q(3, 5), Q(1, 25)
    three = lambda a, b, c: [[Q(1), a, b], [a, Q(1), c], [b, c, Q(1)]]
    cs = frame(Q(-1), Q(1), 200)
    first = [c for c in cs if psd(three(r1, r2, c))]
    check("first interval", (first[0], first[-1]) == (Q(0), Q(24, 25)))
    e1, both = [Q(1), Q(0)], [Q(1), Q(1)]
    worst = lambda a, ends: min(value(r1, r2, s, c, a) for c in ends)
    ok = all(value(r1, r2, s, c, e1) == Q(8, 5) for c in first)
    ok &= all(worst(a, (Q(0), Q(24, 25))) <= Q(8, 5) for a in SWEEP)
    check("first setting: one sensor is best, 8/5", ok)
    check("plug-in value and guaranteed value of (1, 1)", [value(r1, r2, s, c, both) for c in (Q(0), Q(24, 25))] == [Q(49, 3), Q(49, 51)])
    z1, z2 = Q(3, 5), Q(-3, 5)

    def anchored(c):
        e = Q(3, 25) / (1 - c) if c != 1 else Q(0)
        return psd([[Q(1), r1, r2, e], [r1, Q(1), c, z1], [r2, c, Q(1), z2], [e, z1, z2, Q(1)]])

    second = [c for c in cs if anchored(c)]
    check("second interval", (second[0], second[-1]) == (Q(0), Q(7, 25)))
    a = [Q(83), Q(50)]
    ok = min(value(r1, r2, s, c, a) for c in second) == Q(482, 145)
    ok &= all(value(r1, r2, s, Q(7, 25), b) <= Q(482, 145) for b in SWEEP)
    check("second setting: (83, 50) is best, 482/145", ok)
    h, s3 = Q(1, 2), Q(1, 10)
    open_ = [c for c in cs if psd(three(h, h, c))]
    check("third interval", (open_[0], open_[-1]) == (Q(-1, 2), Q(1)))
    t = Q(2, 3)

    def chain(c):
        m = [[Q(1), t, Q(0), c], [t, Q(1), t, Q(0)], [Q(0), t, Q(1), t], [c, Q(0), t, Q(1)]]
        if c <= -1 or not psd(m):
            return False
        e = Q(1, 3) / (1 + c)
        return psd([[Q(1), h, e, e, h]] + [[x] + r for x, r in zip((h, e, e, h), m)])

    fine = frame(Q(-1), Q(1), 60)
    linked = [c for c in fine if chain(c)]
    check("interval with the chain", (linked[0], linked[-1]) == (Q(-1, 2), Q(-1, 3)))
    vals = [min(value(h, h, s3, c, both) for c in cs_) for cs_ in (open_, linked)]
    ok = vals == [Q(5, 16), Q(15, 8)] and vals[1] == 6 * vals[0]
    ok &= all(value(h, h, s3, c, b) <= v for c, v in ((Q(1), vals[0]), (Q(-1, 3), vals[1])) for b in SWEEP)
    check("third setting: 5/16 without and 15/8 with the chain", ok)


def main():
    for part in (part_chain, part_nuisance, part_invariance, part_noise, part_minimax):
        part()
    print(f"{sum(RESULTS)} of {len(RESULTS)} checks passed")
    return 0 if all(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
