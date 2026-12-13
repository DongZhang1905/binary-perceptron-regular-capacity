"""Verify the negative martingale test in Appendices D and E.

Arb encloses the quadratures and their error terms. Floating-point
proposals for truncations and mesh widths are checked before use.
In a lower sum of nonnegative terms we may omit any terms.
"""

import json
from pathlib import Path
from flint import arb as B, ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled (omit -O and -OO).")
ctx.prec = 192
DATA = Path(__file__).resolve().parent / "data"
S2 = B(2).sqrt()
TAU = (2 * B.pi()).sqrt()


def phi(x):
    return (-x * x / 2).exp() / TAU


def Phi(x):
    return (-x / S2).erfc() / 2


ZERO = B(0)
ONE = B(1)
TWO = B(2)


def data(fn):
    d = json.loads(fn.read_text(encoding="ascii"))
    assert all(
        type(k) is int and k > 0 for k in [d["scale"], d["r"], *d["ratios"], *d["A"]]
    )
    r = B(d["r"]) / d["scale"]
    eta = [B(x) / d["scale"] for x in d["ratios"]]
    m = [B(x) / d["scale"] / r for x in d["A"]]
    assert len(m) == len(eta) + 1 == 173
    assert all(1 < x / y < 2 for x, y in zip(m, m[1:]))
    assert 1 < m[0] / m[-1] < 10**7
    assert B(".21") < r < B(".30") and m[0] > 1
    tau = [r]
    for t in eta:
        assert 0 < t < 1
        tau.append(tau[-1] * t * t)
    J = sum(x * (y - z) for x, y, z in zip(m, tau, tau[1:] + [ZERO], strict=True))
    assert J > B(".50")
    return tau, m, eta


def row(tau, m, eta, N=24, strip=".38", edge=23, top=15, cutoff=26):
    """Lower D and E w(0), upper E H_Q^2, lower E H_{1-tau_i}^2 at all later knots."""
    sig = [(1 - t * t).sqrt() for t in eta] + [ONE]
    B0 = B(strip)
    assert 0 < B0 < 1 and all(B0**2 < s * s * B("1.6") for s in sig)
    den = (TWO * B.pi() * B0 * N).exp() - 1
    assert den > 10**20
    n = len(eta)
    assert edge > top >= 15 and cutoff >= 24
    assert (B(1) / N) / min(sig) < B(".25")
    x = [B(k) / N for k in range(-edge * N, edge * N + 1)]
    size = len(x)
    L = edge * N
    lo = [[Phi(y) for y in x]]
    hi = [lo[0]]
    der = [[phi(y) for y in x]]
    du = der[0]
    power = []
    epss = []
    cap = m[0] / m[-1]
    # Outside the grid, Phi(x)^cap <= p <= Phi(x).  Also 0 < p' <= cap*phi(x).
    short = Phi(B(-edge))
    tail = 2 * Phi(B(-cutoff))
    capd = phi(B(edge)) * cap
    capr = 1 - short * cap
    assert capr > 0
    dnorm = cap * phi(ZERO)
    for j in range(n - 1, -1, -1):
        t, s, u = eta[j], sig[j], sig[j + 1]
        d = m[j] / m[j + 1]
        eps = 2 * ((B0**2 / 2) * (t * t / (s * s) + d / (u * u))).exp() / den
        assert 0 < eps < B("1.e-17")
        epss.append(eps)
        low, upp = lo[-1], hi[-1]
        assert all(0 < y for y in low)
        e = [a ** (d - 1) for a in low]
        f = [a ** (d - 1) for a in upp]
        power.append(e)
        a0 = [l * e0 for l, e0 in zip(low, e)]
        a1 = [h * f0 for h, f0 in zip(upp, f)]
        g0 = [g * e0 for g, e0 in zip(der[-1], e)]
        g1 = [g * f0 for g, f0 in zip(du, f)]
        step = t / (s * N)
        ratio = (-step * step).exp()
        w = step * phi(ZERO)
        # Finite summation ranges for each real grid point.
        newl = []
        newu = []
        newd = []
        newdu = []
        lower = (1 / (1 + eps)).lower()
        upper = (1 / (1 - eps)).upper()
        for i in range(-L, L + 1):
            l = int((i - cutoff * float(s.mid()) * N) / float(t.mid())) - 2
            h = int((i + cutoff * float(s.mid()) * N) / float(t.mid())) + 2
            z = (t * l - i) / (N * s)
            assert z < -cutoff and (t * h - i) / (N * s) > cutoff
            K = w * (-z * z / 2).exp()
            R = (-z * step - step * step / 2).exp()
            l += L
            h += L
            a = b = c = fv = ZERO
            outl = outr = ZERO
            for k in range(l, min(0, h + 1)):
                outl += K
                K *= R
                R *= ratio
            for k in range(max(l, 0), min(h + 1, size)):
                a += K * a0[k]
                b += K * a1[k]
                c += K * g0[k]
                fv += K * g1[k]
                K *= R
                R *= ratio
            for k in range(max(size, l), h + 1):
                outr += K
                K *= R
                R *= ratio
            # At x>edge use p_{j+1}^d >= 1-cap*Phi(-edge).
            newl.append(((a + outr * capr) * lower).lower())
            newu.append(((b + outl * short + outr + tail) * upper).min(ONE).upper())
            newd.append((c * d / t * lower).lower())
            newdu.append(
                ((fv + (outl + outr) * capd + tail * dnorm) * d / t * upper).upper()
            )
        lo.append(newl)
        hi.append(newu)
        der.append(newd)
        du = newdu
    lo.reverse()
    hi.reverse()
    der.reverse()
    power.reverse()
    epss.reverse()
    r = tau[0]
    z = ((1 - r) / r).sqrt()
    assert 1 < z < 2 and 1 - r > B(".5")
    init = range(L - top * N, L + top * N + 1)
    W = [phi(y / z) / (N * z) for y in x]
    D = (-2 / m[0]) * (sum(W[k] * hi[0][k].log() for k in init) + B(2) * 10**10 / den)
    qrt = (1 - r).sqrt()
    rt = r.sqrt()
    assert du[L] / (lo[0][L] * rt * m[0]) < 2
    k0 = top / z
    assert k0 > 7
    omitted = 2 * (k0 * phi(k0) + Phi(-k0))
    second = ZERO
    w0 = ZERO
    fwd = [ZERO] * size
    ieps = 50 * (B0 * B0 / (2 * z * z)).exp() / den
    assert ieps < B("1e-16")
    for k in init:
        assert lo[0][k] > 0 and hi[0][k] > 0 and der[0][k] > 0
        Hlo = der[0][k] / (hi[0][k] * m[0] * rt)
        Hhi = du[k] / (lo[0][k] * m[0] * rt)
        second += W[k] * Hhi**2
        w0 -= W[k] * x[k] * (Hlo if k < L else Hhi) / (z * qrt)
        fwd[k] = W[k] / hi[0][k] / (1 + ieps)
    h2 = [((second + 36 * omitted) / (1 - ieps)).upper()]
    w0 = (w0 - B(10**4) / den - 12 * omitted).lower()
    D = D.lower()
    assert D > 0 and w0 > 0
    print("D lower", D.str(17))
    print("w0 lower", w0.str(17))
    print("First second moment upper", h2[0].str(17))
    # Forward transposes of the nonnegative kernels for p_j E[H_i^2|X_j].
    # Omission and division by 1+5*eps give a lower bound at every step.
    for j in range(n):
        t, s = eta[j], sig[j]
        step = t / (s * N)
        ratio = (-step * step).exp()
        w = step * phi(ZERO) / (1 + 5 * epss[j])
        nxt = [ZERO] * size
        # Any terms may be dropped in this lower bound.
        S = 13
        for i in range(-L, L + 1):
            if fwd[i + L].is_zero():
                continue
            l = max(-L, int((i - S * float(s.mid()) * N) / float(t.mid())) - 2)
            h = min(L, int((i + S * float(s.mid()) * N) / float(t.mid())) + 2)
            if l > h:
                continue
            z0 = (t * l - i) / (N * s)
            K = fwd[i + L] * w * (-z0 * z0 / 2).exp()
            R = (-z0 * step - step * step / 2).exp()
            for k in range(l + L, h + L + 1):
                nxt[k] += K
                K *= R
                R *= ratio
        fwd = [(a * b).lower() for a, b in zip(nxt, power[j])]
        assert all(a >= 0 for a in fwd)
        h2.append(
            (
                sum(y * g * g / p for y, g, p in zip(fwd, der[j + 1], hi[j + 1]))
                / (m[j + 1] ** 2 * tau[j + 1])
            ).lower()
        )
        assert h2[-1] > h2[-2]
    return D, w0, h2


def column(a, m, h2, rad=15):
    """Upper bound for the centered V on the modified, increasing variance list."""
    assert rad >= 12
    h = [(a * x).sqrt() for x in h2]
    b = [x * y for x, y in zip(m, h, strict=True)]
    n = len(m) - 1
    assert all(B("1") < x < 10 for x in b)
    z = [y / x for x, y in zip(h, h[1:])]
    assert all(1 < x < B("1.5") for x in z)
    s = [(x * x - 1).sqrt() for x in z]
    strips = []
    mesh = []
    for i, x in enumerate(s):
        k = b[i] * x
        K = (k + (k * k + 4).sqrt()) / 2
        u = B("1.25") * x / K
        strips.append(u)
    strips.append(B("1.4") / b[-1])
    assert b[-1] * strips[-1] < B.pi() / 2
    for i, u in enumerate(strips):
        fac = 0 if i == 0 else z[i - 1] / s[i - 1]
        # Round up in floating point as a proposal.  All error bounds use the checked mesh.
        need = 53 if i == 0 else 53 + float((u * fac).mid()) ** 2 / 2
        mesh.append(max(27, int(need / (6.28 * float(u.mid()))) + 2))
    assert all(0 < y < 300 for y in mesh)
    tail = 4 * Phi(B(-13))
    N = mesh[-1]
    v = [
        B(k) / N + (1 + (-2 * b[-1] * k / N).exp()).log() / b[-1]
        for k in range(rad * N + 1)
    ]
    maxeps = ZERO
    for i in range(n - 1, -1, -1):
        N0 = mesh[i]
        r = z[i]
        sd = s[i]
        c = b[i]
        d = m[i] / m[i + 1]
        u = strips[i + 1]
        grow = ZERO if i == n - 1 else d / (s[i + 1] ** 2)
        eps = (
            2
            * ((r * r / (sd * sd) + grow) * u * u / 2).exp()
            / ((2 * B.pi() * N * u).exp() - 1)
        )
        assert eps < B("1e-18")
        maxeps = maxeps.max(eps)
        end = int((rad + float((c * sd * sd + 14 * sd).mid())) * N / float(r.mid())) + 4
        end = max(end, rad * N)
        assert r * end / N - rad > c * sd * sd + 13 * sd
        vv = [(r * c * x).exp() for x in v]
        factor = (r * c / N).exp()
        for k in range(rad * N, end):
            vv.append(vv[-1] * factor)
        step = r / (sd * N)
        ratio = (-step * step).exp()
        k0 = step * phi(ZERO)
        aff = (r * c * v[0]).exp() * tail
        b2 = c * c * sd * sd / 2
        out = []
        for k in range(rad * N0 + 1):
            y = B(k) / N0
            l = (
                int(
                    (float(y.mid()) - float((c * sd * sd + 13 * sd).mid()))
                    * N
                    / float(r.mid())
                )
                - 2
            )
            p = (
                int(
                    (float(y.mid()) + float((c * sd * sd + 13 * sd).mid()))
                    * N
                    / float(r.mid())
                )
                + 2
            )
            l = max(-end, l)
            p = min(end, p)
            assert (
                y - r * l / N > c * sd * sd + 13 * sd
                and r * p / N - y > c * sd * sd + 13 * sd
            )
            a0 = (r * l / N - y) / sd
            w = k0 * (-a0 * a0 / 2).exp()
            R = (-a0 * step - step * step / 2).exp()
            val = ZERO
            for t in range(l, p + 1):
                val += w * vv[abs(t)]
                w *= R
                R *= ratio
            centered = (val * (-b2 - c * y).exp() + aff) / (1 - eps)
            assert centered > 0
            out.append((y + centered.log() / c).upper())
        v = out
        N = N0
    assert v[0] < 3 and strips[0] < 1 and b[0] > 1
    # Gaussian initial integral, relative-to-linear tail bounded by v(0).
    err = 200 / ((2 * B.pi() * N * strips[0]).exp() - 1)
    assert err < B("1e-16")
    base = (sum(2 * phi(B(i) / N) * p for i, p in enumerate(v)) - phi(ZERO) * v[0]) / N
    rem = 2 * (v[0] * Phi(B(-rad)) + phi(B(rad)))
    result = (h[0] * (base + rem + err)).upper()
    print("Column upper", result.str(19))
    print("Column strip errors", maxeps.str(6), err.str(6))
    return result


def main():
    tau, m, eta = data(DATA / "upper_bound.json")
    a = B("0.7624262932")
    print("Upper test at a = 0.7624262932")
    print("Positive slopes", len(m))
    D, w0, h2 = row(tau, m, eta)
    C = column(a, m, h2)
    S = C - a * (D + w0) / 2
    assert D > B("1.06371340850029")
    assert w0 > B("0.62554047159328")
    assert C < B("0.64396578698118")
    assert S < B("-5.55e-11")
    assert S * m[-1] < B("-1.42e-15")
    print("S upper", S.str(20))
    print("S upper after unit normalization", (S * m[-1]).str(15))
    print("PASS  S_a(m) < -5.55e-11")


if __name__ == "__main__":
    main()
