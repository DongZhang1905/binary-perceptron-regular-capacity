"""Check the feasible construction at density 0.7624006147 (Appendix C).

All input coefficients are integers. The stationary inequalities use
fractions. The remaining enclosures use Arb, including the tests of
strict inequalities for every Bernstein coefficient.
"""

import argparse
import csv
import json
from fractions import Fraction as F
from math import comb, floor
from pathlib import Path

from flint import arb as B, ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled (omit -O and -OO).")
ctx.prec = 192
DATA = Path(__file__).resolve().parent / "data"
S2 = B(2).sqrt()


def ball(x):
    if isinstance(x, F):
        return B(x.numerator) / x.denominator
    return B(x)


def plus(u, v):
    return [a + b for a, b in zip(u, v, strict=True)]


def times(c, u):
    return [c * a for a in u]


def diff(u, dt):
    return times((len(u) - 1) / dt, [b - a for a, b in zip(u, u[1:])])


def mul(u, v):
    n, m = len(u) - 1, len(v) - 1
    ans = [F(0)] * (n + m + 1)
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            ans[i + j] += a * b * F(comb(n, i) * comb(m, j), comb(n + m, i + j))
    return ans


def prod(U, V):
    n = len(U) - 1
    m = len(V) - 1
    W = [B(0)] * (n + m + 1)
    for i, u in enumerate(U):
        for j, v in enumerate(V):
            W[i + j] += u * v * comb(n, i) * comb(m, j) / comb(n + m, i + j)
    return W


def split(U, t):
    a = ball(t)
    L = []
    R = []
    while U:
        L.append(U[0])
        R.append(U[-1])
        U = [u + (v - u) * a for u, v in zip(U, U[1:])]
    return L, R[::-1]


def part(U, l, r):
    assert F(0) <= l < r <= F(1)
    return split(split(U, r)[0], l / r)[1]


def stationary(raw):
    """Build the quintics and test the two differential inequalities exactly."""
    n, d = raw["n"], raw["degree"]
    h = F(raw["dy"], 1000)
    Y = [F(raw["y0"], 1000) + h * i for i in range(n + 1)]
    L = Y[-1]
    assert (n, d, h, Y[0], L) == (170, 5, F(25, 1000), F(275, 1000), F(4525, 1000))
    sig = [F(c, 10**7) for c in raw["volatility"]]
    assert len(sig) == n + 1 and sig[:2] == [0, 0] and sig[-1] == 1
    assert all(0 <= v <= 1 for v in sig)
    a = raw["coefficients"]
    assert len(a) == (d - 1) * n + 1
    A = []
    count = 0
    for i in range(n):
        b = [F(c, 10**15) for c in a[4 * i : 4 * i + 6]]
        if i == n - 1:
            b.append(b[4] * (2 / L - L) * h / d)
        v = [b[0], b[0] + b[1], b[2], b[3], b[4] - b[5], b[4]]
        if A:
            assert v[0] == A[-1][-1]
            assert v[1] - v[0] == A[-1][-1] - A[-1][-2]
        A.append(v)
        S = sig[i : i + 2]
        Z = [1 - s for s in S]
        target = mul(mul(Z, Z), [1] * (d - 1))
        assert min(v) > 0 and all(x >= y for x, y in zip(v, target, strict=True))
        dy = diff(v, h)
        M = plus(times(-1, v), times(F(-1, 2), mul(Y[i : i + 2], dy)))
        R = plus(M, times(F(-1, 2), mul(mul(S, S), diff(dy, h))))
        assert min(M) >= 0 and min(R) >= 0
        count += len(M) + len(R)
    assert (F(1, 2) - 1 / (L * L)) * A[-1][-1] >= 0
    assert count == 2040
    print("Differential coefficients checked", count)
    return Y, A


def tail_cells(y, raw):
    """Enclose cell averages of H, using monotonicity beyond the last knot."""
    Y, A = stationary(raw)
    L = Y[-1]
    assert Y[1] < y[0] and y[-1] > L > 2

    def upper(z):
        assert z >= L
        return ball(A[-1][-1] * (z / L) ** 2) * ball((L * L - z * z) / 2).exp()

    av = []
    for a, b in zip(y, y[1:]):
        val = B(0)
        for l, r, g in zip(Y, Y[1:], A):
            u = max(l, a)
            v = min(r, b)
            if v <= u:
                continue
            vals = part(list(map(ball, g)), (u - l) / (r - l), (v - l) / (r - l))
            val += sum(vals) * ball((v - u) / len(g))
        if b > L:
            s = max(a, L)
            d = (b - s) / 128
            val += sum(upper(s + j * d) for j in range(128)) * ball(d)
        av.append(val / ball(b - a))
    return av, upper(y[-1])


def column_data(obj):
    """Absolute column masses, Gaussian quantile integrals and normalized path."""
    den = obj["den"]
    x = [B(i) / den for i in obj["x"]]
    n = len(x) - 1
    assert obj["x"][0] == 0 and obj["x"][-1] == den
    dx = [v - u for u, v in zip(x, x[1:])]
    a = [1 - (u * u + u * v + v * v) / 3 for u, v in zip(x, x[1:])]
    assert min(dx) > 0 and min(a) > 0

    def norm(raw):
        assert len(raw) == n and min(raw) > 0 and sum(raw) == den
        return [B(i) / den for i in raw]

    m = norm(obj["m"])
    r = sum(t * h for t, h in zip(m, a))
    c = J = B(0)
    start = B(0)
    p = B(0)
    for j in range(n):
        p += m[j]
        if j < n - 1:
            assert p < 1
            end = S2 * p.erfinv()
            u = end.erf()
            v = ((B(3) / 2).sqrt() * end).erf()
        else:
            u = v = B(1)
        z = dx[j] / m[j]
        c += z * (u - start.erf())
        J += z * z * (v - ((B(3) / 2).sqrt() * start).erf())
        start = end
    c /= B.pi().sqrt()
    J *= 2 / (B.pi() * B(3).sqrt())
    u = [t * h / r for t, h in zip(m, a)]
    path = [u] + [norm(mass) for mass in obj["path"]]
    assert 0 < r < 1 and c > 0 and J > 0
    return dx, a, r, c, J, path


def entry(r, c, J, y, m, b, al):
    """Compute the entry and stability ratios, including the atom at B."""
    s = r.sqrt()
    Q = 1 - r
    R = Q.sqrt()
    u1 = u2 = corr = grad = B(0)
    left1 = left2 = B(-1)
    p = B(0)
    for j, n in enumerate(m):
        lo = ball(y[j])
        d = ball(y[j + 1] - y[j])
        u1 += n * (lo + d / 2)
        u2 += n * (lo**2 + lo * d + d**2 / 3)
        p += n
        assert 0 < p < 1
        g = S2 * (2 * p - 1).erfinv()
        right1 = g.erf()
        right2 = (g * (B(3) / 2).sqrt()).erf()
        corr += d / n * (right1 - left1)
        grad += (d / n) ** 2 * (right2 - left2)
        left1, left2 = right1, right2
    u1 += (1 - p) * ball(y[-1])
    u2 += (1 - p) * ball(y[-1] ** 2)
    corr /= 4 * B.pi().sqrt()
    grad /= 4 * B(3).sqrt() * B.pi()
    E = r * u2 + 2 * b * s * u1 + b**2 + Q - 2 * s * R * corr
    DS = 1 - 2 * s / R * corr + (r / Q) * grad
    print("Initial residual variance", r.str(14))
    print("Upper atom mass", (1 - p).str(10))
    assert E > 0 and DS > 0 and c * c > al * E and J * DS < E
    return c * c / E, J * DS / E


def refine(a, b, c, levels):
    if levels == 0:
        yield a
        yield b
        yield c
        return
    l = (a + b) / 2
    r = (b + c) / 2
    m = (l + r) / 2
    yield from refine(a, l, m, levels - 1)
    yield from refine(m, r, c, levels - 1)


def col_speed(u, k, dx, A, levels):
    """Lower bound on column affinity by spatial subdivision."""
    n = len(u)
    s = B(0)
    D = []
    for i in range(n):
        D.append(s * dx[i])
        s += k[i] / A[i]
    assert s > 0
    K = cost = B(0)
    for i in reversed(range(n)):
        left = K + 2 * D[i] + dx[i] * k[i] / A[i]
        mid = left - D[i]
        assert left > 0 and mid > 0, (i, left, mid)
        cost += (dx[i] * u[i] / A[i]).sqrt() * sum(
            v.sqrt() for v in refine(left, mid, K, levels)
        )
        K = left
    return cost / (3 * 2**levels)


def row_bound(y, m, dm, L, levels):
    """Upper bound on the row cost, including the endpoint flux test."""
    P = K = cost = B(0)
    for j, (s, rate) in enumerate(zip(m, dm, strict=True)):
        d = ball(y[j + 1] - y[j])
        u = ball(y[j])
        p = P + 2 * (rate - s)
        mid = K + (u * s + d * P) / 2
        k = K + (u + d / 2) * s + d * (P + p) / 2
        assert k > 0 and mid > 0, ("row variance", j, k, mid)
        sr = s.sqrt()
        for v in refine(K, mid, k, levels):
            cost += (sr - (d * v).sqrt()).max(B(0)) ** 2
        P = p
        K = k
    assert P + K / L < 0, ("flux", P, K / L)
    return cost / (3 * 2**levels)


def elevate(P, d):
    Q = P
    while len(Q) < d + 1:
        k = len(Q)
        Q = (
            [Q[0]]
            + [
                [((k - j) * s + j * t) / k for s, t in zip(Q[j], Q[j - 1], strict=True)]
                for j in range(1, k)
            ]
            + [Q[-1]]
        )
    assert len(Q) == d + 1
    return Q


def derived(P, h):
    k = len(P) - 1
    return elevate(
        [
            [(t - s) * k / h for s, t in zip(p, q, strict=True)]
            for p, q in zip(P, P[1:])
        ],
        k,
    )


def divs(P, n):
    """Bisect the time controls by the de Casteljau algorithm."""
    if n == 0:
        return [P]
    A = []
    D = []
    while P:
        A.append(P[0])
        D.append(P[-1])
        P = [[(x + y) / 2 for x, y in zip(a, b, strict=True)] for a, b in zip(P, P[1:])]
    return divs(A, n - 1) + divs(D[::-1], n - 1)


def speeds(U, h, dx, A, sl, tl):
    R = [
        [v - w for v, w in zip(p, q, strict=True)]
        for p, q in zip(U, derived(U, h), strict=True)
    ]
    out = []
    for a, b in zip(divs(U, tl), divs(R, tl), strict=True):
        z = out[-1][-1:] if out else []
        for u, k in zip(a[len(z) :], b[len(z) :], strict=True):
            z.append(col_speed(u, k, dx, A, sl))
        out.append(z)
    return out


def charges(y, M, h, L, al, extra, d, sl, tl):
    U = elevate(M, d)
    R = elevate(derived(M, h), d)
    out = []
    for a, b in zip(divs(U, tl), divs(R, tl), strict=True):
        z = out[-1][-1:] if out else []
        for u, k in zip(a[len(z) :], b[len(z) :], strict=True):
            z.append(al * row_bound(y, u, k, L, sl) + extra)
        out.append(z)
    return out


def integers(x):
    if isinstance(x, dict):
        return all(integers(z) for z in x.values())
    if isinstance(x, list):
        return all(integers(z) for z in x)
    return type(x) is int


def check():
    initial = json.loads((DATA / "initialization.json").read_text(encoding="ascii"))
    continuation = json.loads((DATA / "continuation.json").read_text(encoding="ascii"))
    assert integers(initial) and integers(continuation)
    assert not (initial.keys() & continuation.keys())
    obj = {**initial, **continuation}
    den = obj["den"]
    d = obj["degree"]
    assert den == 10**22 and d == 3 and obj["reserve"] == 1
    assert len(obj["x"]) == 921 and len(obj["y"]) == 1785
    a = B(7624006147) / 10**10
    b = B(obj["reserve"]) / 10**6
    print("Lower test at a = 0.7624006147")
    dx, A, r, c, J, path = column_data(obj)
    tau = [F(z, 1000) for z in obj["tau"]]
    assert tau[0] == 0 and tau[-1] == 19 and all(v < u for v, u in zip(tau, tau[1:]))
    assert len(tau) == 123 and len(path) == 1 + d * (len(tau) // 2)
    y = [F(i, den) for i in obj["y"]]
    assert y[0] == F(35, 100) and F(8449, 1000) < y[-1] < F(8451, 1000)
    assert all(l < h for l, h in zip(y, y[1:]))

    def parse(m):
        assert len(m) + 1 == len(y) and min(m) > 0
        return [B(i) / den for i in m]

    n = parse(obj["n"])
    M = [[z / r for z in n]] + [parse(v) for v in obj["rows"]]
    T = F(obj["switch"], 1000)
    L = B(obj["exit"])
    assert T == 17 and T in tau[::2] and len(M) == tau.index(T) + 1 and L == 100
    cap, rho = entry(r, c, J, y, n, b, a)
    assert B(".25402081") < r < B(".25402082")
    assert B(".76240061478") < cap < B(".76240061479")
    assert B(".99999899990") < rho < B(".99999899991")
    print("Initialization c^2/E_Delta", cap.str(20))
    print("Stability J_f D_S/E_Delta", rho.str(20))
    H, end = tail_cells(y, obj["stationary"])
    extra = a * end * ball(T).exp() / r
    post = a * sum(s * v for s, v in zip(H, M[-1], strict=True)) + extra
    assert extra < B("5.53e-8") and post < B("5.481823")
    print("Exit allowance", extra.str(10))
    print("Row cost after switch, upper", post.str(14))

    # Two bisections in space and one in time. Square the cubic and
    # elevate the cost to degree six before subtracting coefficients.
    sl, tl = 2, 1
    bounds = []
    for j in range(len(tau) // 2):
        left, right = tau[2 * j], tau[2 * j + 2]
        h = ball(right - left)
        assert tau[2 * j + 1] == (left + right) / 2
        V = speeds(path[d * j : d * (j + 1) + 1], h, dx, A, sl, tl)
        W = (
            charges(y, M[2 * j : 2 * j + 3], h, L, a, extra, d, sl, tl)
            if left < T
            else [[post] * (d + 1)] * len(V)
        )
        assert len(V) == len(W) == 2
        for p, q in zip(V, W, strict=True):
            gap = [
                u - v
                for u, v in zip(prod(p, p), prod(q, [B(1)] * (d + 1)), strict=True)
            ]
            assert len(gap) == 7
            z = gap[0]
            for coeff in gap[1:]:
                z = z.min(coeff)
            assert z > (B("3.69e-7") if left < T else B("0.001436"))
            bounds.append(z)
    assert len(bounds) == 122
    h = col_speed(path[-1], path[-1], dx, A, sl)
    tail = h * h - post
    assert tail > B("0.001436")
    split_index = tau.index(T)
    k = tau.index(F(350, 1000))
    assert tau[k + 1] == F(375, 1000)
    assert (
        all(bounds[k] < v for j, v in enumerate(bounds) if k != j) and bounds[k] < tail
    )
    print("Polynomial comparisons", len(bounds))
    print("Minimum slack lower bound before switch", bounds[k].str(14))
    print(
        "Minimum slack lower bound from switch",
        min(bounds[split_index:] + [tail]).str(14),
    )
    print("Constant tail slack lower bound", tail.str(14))
    print("PASS  feasible at 0.7624006147")
    return obj["tau"], bounds


def export_csv(filename, tau, bounds):
    """Round down for Figure 3. The proof does not read this file."""
    scale = 10**14
    with filename.open("w", encoding="ascii", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["tau_start", "tau_end", "slack_lower_bound"])
        for left, right, z in zip(tau[:-1], tau[1:], bounds, strict=True):
            k = floor(float(z.lower()) * scale)
            while not B(k) / scale < z:
                k -= 1
            assert k > 0
            writer.writerow(
                [
                    f"{left//1000}.{left%1000:03d}",
                    f"{right//1000}.{right%1000:03d}",
                    f"{k//scale}.{k%scale:014d}",
                ]
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--csv", type=Path, help="also export the 122 bounds for Figure 3"
    )
    args = parser.parse_args()
    tau, bounds = check()
    if args.csv is not None:
        export_csv(args.csv, tau, bounds)
