"""Finite interval proof for the balanced passive family (Paper II).

Run with python3 -B balanced.py. No external dependencies. All proof decisions
use integers and Fractions. The units of lengths and coefficients in the
geometric certificate are 1/S. The intermediate squared lengths have units
1/S**2. The interpolation of the physical curve uses certify.I.
"""
from functools import lru_cache
from fractions import Fraction as F
from math import isqrt, comb

from certify import I, series, require

S = 10**12
STEPS = 80
N = 100
ZBINS = 128


def up(x, y):
    """Integer ceiling of x/y for y positive."""
    return -((-x)//y)


def lattice(x):
    return up(x.numerator*S, x.denominator)


def root_up(x):
    return isqrt(x)+1


def sphere_bound(major, middle, minor):
    """Spherical mean rounded up by dropping the negative series tail.

    The two rows contain binom(2k,k) (beta/4)^k and the same for gamma,
    rounded down. Their convolution divided by (2k+1) binom(2k,k)/4^k
    is the kth spherical moment of beta*n_2^2 + gamma*n_3^2.
    """
    require(major >= middle >= minor > 0, "sorted axes")
    x = major**2
    beta = (x-middle**2)*S//x
    gamma = (x-minor**2)*S//x
    rows, cols = [S], [S]
    coefficient, out = S//2, S
    for k in range(1, N+1):
        rows.append(rows[-1]*(2*k-1)*beta//(2*k*S))
        cols.append(cols[-1]*(2*k-1)*gamma//(2*k*S))
        series_sum = sum(a*b for a, b in zip(rows, reversed(cols)))
        moment = series_sum*4**k//((2*k+1)*comb(2*k, k)*S)
        out -= coefficient*moment//S
        coefficient = coefficient*(2*k-1)//(2*k+2)
    return up(major*out, S)


def circle_bound(middle, minor):
    """Mean radius of the shortest planar section, rounded down."""
    y = middle**2
    beta = up((y-minor**2)*S, y)
    require(beta < S, "circle tail ratio")
    term, out = S//4, S
    for k in range(1, N+1):
        current = up(term*beta, S)
        out -= current
        term = up(current*(2*k+1)*(2*k-1), (2*k+2)**2)
    out -= up(term*beta, S-beta)
    return middle*out//S


class Jet:
    """Intervals for a function, its first derivative and its second."""
    def __init__(self, f, fp=I(0), fpp=I(0)):
        self.f, self.fp, self.fpp = f, fp, fpp

    def __neg__(self):
        return Jet(-self.f, -self.fp, -self.fpp)

    def __add__(self, b):
        if not isinstance(b, Jet):
            b = Jet(I(b))
        return Jet(self.f+b.f, self.fp+b.fp, self.fpp+b.fpp)

    __radd__ = __add__

    def __sub__(self, b):
        return self+(-b)

    def __rsub__(self, b):
        return -self+b

    def __mul__(self, b):
        if not isinstance(b, Jet):
            b = Jet(I(b))
        return Jet(self.f*b.f, self.fp*b.f+self.f*b.fp,
                   self.fpp*b.f+2*self.fp*b.fp+self.f*b.fpp)

    __rmul__ = __mul__

    def root(self):
        r = self.f.root()
        first = self.fp/(2*r)
        return Jet(r, first, (self.fpp-2*first.square())/(2*r))

    def reciprocal(self):
        y = 1/self.f
        return Jet(y, -self.fp*y.square(),
                   y.square()*(2*self.fp.square()*y-self.fpp))


@lru_cache(maxsize=None)
def trig(c):
    return series(I(c), 1, 0), series(I(c), 2, 1), series(I(c), 2, 0)


def jets(lo, hi):
    """Canonical bias, X singular value, then the two transverse values."""
    require(0 < lo <= hi <= F("1.25"), "trigonometric monotonicity")
    xl, sl, cl = trig(lo)
    xh, sh, ch = trig(hi)
    x, s, c = I(xh.lo, xl.hi), I(sl.lo, sh.hi), I(ch.lo, cl.hi)
    x, s, c = Jet(x, -x, x), Jet(s, c, -s), Jet(c, -s, -c)
    r = (1-x*x*x*x)*F(1, 2)
    t = x*s
    R = (r*r+4*t*t).root()
    p = x*c
    h = (1-p*p).root().reciprocal()
    return p*r*h*h, 1-r*h*h, h*(R+r)*F(1, 2), h*(R-r)*F(1, 2)


def envelope(lo, hi):
    """Upper endpoints from a bound on the linear interpolation error."""
    u, v = jets(lo, lo), jets(hi, hi)
    h = (hi-lo)/4
    ranges = [jets(lo+i*h, lo+(i+1)*h) for i in range(4)]
    err = [max(0, max(-j[k].fpp.lo for j in ranges))*(hi-lo)**2/8
           for k in range(4)]
    return ([lattice(z.f.hi+e) for z, e in zip(j, err)] for j in (u, v))


def stretch(c):
    """Choose one parent parameter at this node. Its optimality is irrelevant."""
    if c < F(".10"):
        return 102*S*S//(100*isqrt(c.numerator*S*S//c.denominator))
    pts = [(100, 3200), (150, 2410), (200, 1960), (250, 1740), (300, 1590),
           (350, 1460), (400, 1360), (450, 1280), (500, 1220), (550, 1170),
           (600, 1140), (700, 1100), (800, 1070), (900, 1050), (1000, 1040),
           (1250, 1020)]
    for (x, a), (y, b) in zip(pts, pts[1:]):
        if 1000*c <= y:
            return lattice((a+(1000*c-x)*(b-a)/(y-x))/1000)
    raise ArithmeticError("stretch extrapolation")


def belt_shapes():
    """Lower bounds on the belt integral and on its complementary factor."""
    pi_lo = F("3.14159265358979")
    pi_hi = F("3.14159265358980")

    def arctan(k):
        q = sum(F((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(16))
        return q, q+F(1, 33*k**33)

    a, b = arctan(5)
    c, d = arctan(239)
    require(pi_lo < 16*a-4*d < 16*b-4*c < pi_hi, "Machin")
    for i in range(35):
        s = F(i, 40)
        area, coef = s, F(1, 2)
        for k in range(1, STEPS+1):
            area -= coef*s**(2*k+1)/(2*k+1)
            coef *= F(2*k-1, 2*k+2)
        lower = area-coef*s**(2*STEPS+3)/((2*STEPS+3)*(1-s*s))
        yield lattice(s), lattice(lower)-1 if i else 0, S-lattice(4*area/pi_lo)


BELTS = list(belt_shapes())


def pair_thresholds(a, mu, m, B, t1, t2, t3, slack=0):
    """Lower bounds on pair angles z still needing a triple test.

    Each candidate is a sufficient condition p >= (A-B*d)/k. The cap
    condition uses m only on the coefficient of 1-d. An extra tolerance
    slack always enters the constant term.
    """
    candidates = []
    for s, integral, _ in BELTS:
        candidates.append((2*(m+slack)*S, 2*B*integral, S*S-s*s))
    for j in range(29, 50):
        s = j*S//50
        norm = root_up((2*t1*t1*(S*S+s*S+s*s)
                        +(t2*t2+t3*t3)*(2*S*S-s*S-s*s))//(6*S*S))
        candidates.append((2*(m+slack)*S, 2*(m*S-(S-s)*norm), S*S-s*s))

    def limit(d):
        D = up(a*d, S)
        cur = []
        for intercept, slope, k in candidates:
            R = up(intercept*S-slope*d, k)
            require(R > 0, "positive pair threshold")
            if R*(mu*mu-S*S) >= D*mu*S:
                needed = R*R+up(D*D*mu*mu, mu*mu-S*S)
            else:
                needed = (D+up(R*S, mu))**2
            # The squared untilted length dips at most bin_width^2/4
            # below its chord. Subtract this allowance at both endpoints.
            budget = S*S-needed-up((S//ZBINS)**2, 4)
            if d == S:
                cur.append(S if budget >= 0 else 0)
            else:
                cur.append(min(S, max(0, budget*S//(S*S-d*d))))
        return cur

    last = limit(0)
    levels = []
    for i in range(ZBINS):
        new = limit((i+1)*S//ZBINS)
        # One common choice for both endpoints. A bound of zero signals
        # failure rather than a certificate, checked by the caller.
        levels.append(max(min(x, y) for x, y in zip(last, new)))
        last = new
    return levels


def tilted(r2, D, mu):
    """Signed concave lower bound rounded down. r2 in units of S^2."""
    r = isqrt(r2)
    if r*(mu*mu-S*S) < D*mu*mu:
        return mu*(r-D)//S
    return isqrt(r*r-up(D*D*mu*mu, mu*mu-S*S))


def squares(d, t, p):
    """Simplex-vertex squared lengths scaled by 4*S^4."""
    a, g = S-d, S+d
    if p:
        return ((g*S)**2+(S-t)*(2*S-t)*a*g,
                (2*S*S-t*a)**2, ((S-t)*g)**2, (g*S)**2)
    return ((a*S)**2+t*(S+t)*a*g,
            (t*a)**2, (a*S+t*g)**2, (a*S)**2)


def patchset(x, z):
    """Four corner tetrahedra and the central octahedron."""
    vs = [(x, x, z), (S-x-z, x, z), (x, S-x-z, z), (x, x, S-2*x)]
    mids = {(i, j): tuple((a+b)//2 for a, b in zip(vs[i], vs[j]))
            for i in range(4) for j in range(i)}
    return [[vs[i]]+[v for key, v in mids.items() if i in key]
            for i in range(4)]+[list(mids.values())]


def certificate(data, mu, slack=0):
    """Test one upper envelope node. Return status and cell statistics."""
    a, axis, one, three = data
    require(mu > S and min(data) > 0 and slack >= 0, "node domain")
    # Prove at the slightly enlarged stretched X axis. Reducing the
    # stretched norm decreases the subtracted w pointwise in the dual.
    tau = sorted([up(axis*mu, S), one, three], reverse=True)
    m = sphere_bound(*tau)
    B = circle_bound(tau[1], tau[2])
    require(B > 0 and m > 0 and S % ZBINS == 0, "spherical data")
    if 2*(m+slack) >= S:
        return False, "mean", m
    levels = pair_thresholds(a, mu, m, B, *tau, slack=slack)
    x = min(levels)
    if not x:
        return False, "pair", levels.index(0)
    if 3*x >= S:
        return True, 0, 0

    rules = []
    for s, integral, e in BELTS[:30]:
        s2 = s*s//S
        gain = 2*integral*B//S
        rules.append((S-s2, e, gain))
        if s:
            rules.append((e, S-s2, gain))

    def solve(patch, d0, d1, t0, t1, depth):
        nonlocal cells, deepest, reason
        corners = []
        # Error below the bilinear interpolation of either squared length.
        dec = up((d1-d0)**2, 16)+up((t1-t0)**2, 4)
        for d in (d1, d0):
            for t in (t1, t0):
                ep = squares(d, t, True)
                eq = squares(d, t, False)
                dp = up((S-t)*d*a, S*S)
                dq = up(t*d*a, S*S)
                for x0, y, z0 in patch:
                    rem = S-x0-y-z0
                    rp = (rem*ep[0]+x0*ep[1]+y*ep[2]+z0*ep[3])//(4*S**3)-dec
                    rq = (rem*eq[0]+x0*eq[1]+y*eq[2]+z0*eq[3])//(4*S**3)-dec
                    if min(rp, rq) < 0:
                        corners = []
                        break
                    p = tilted(rp, dp, mu)
                    q = tilted(rq, dq, mu)
                    corners.append((p, q, d, (S-t)*d//S))
                if not corners:
                    break
            if not corners:
                break
        if corners:
            limit = 2*(m+slack)*S
            for k, l, gain in rules:
                if all(k*p+l*q+gain*d >= limit for p, q, d, _ in corners):
                    cells += 1
                    deepest = max(depth, deepest)
                    return True
            for s, integral, _ in BELTS[:28]:
                s2 = s*s//S
                k = S-up((S+t1)*s2, S)
                l = S+(S-t1)*s2//S
                gain = 2*integral*B//S
                if all(k*p+l*q+gain*D >= limit for p, q, _, D in corners):
                    cells += 1
                    deepest = max(depth, deepest)
                    return True
        if depth >= 24:
            reason = (d0, t0, patch[0])
            return False
        if d1-d0 >= t1-t0:
            dm = (d1+d0)//2
            return (solve(patch, d0, dm, t0, t1, depth+1)
                    and solve(patch, dm, d1, t0, t1, depth+1))
        tm = (t1+t0)//2
        return (solve(patch, d0, d1, t0, tm, depth+1)
                and solve(patch, d0, d1, tm, t1, depth+1))

    cells = deepest = 0
    reason = None
    for j in range(0, ZBINS, 4):
        z = min(levels[j:j+4])
        if 2*x+z >= S:
            continue
        # Round down to even multiples so all edge midpoints are exact.
        for patch in patchset(x//2*2, z//2*2):
            if not solve(patch, j*S//ZBINS, (j+4)*S//ZBINS, 0, S, 0):
                return False, "triple", reason
    return True, cells, deepest


def knots():
    points = [F(".001")]
    while points[-1] < F(".15"):
        points.append(min(F(".15"), points[-1]*F("1.10")))
    for bound, step in [(".30", ".015"), (".60", ".03"), ("1.25", ".05")]:
        while points[-1] < F(bound):
            points.append(min(F(bound), points[-1]+F(step)))
    return points


def tails():
    """Short and long interaction constants used in the analytic tails."""
    c = F(".001")
    require((1-F("2.47")*c)**2 < (1-c)*(1-F("3.9")*c), "small tilt")
    require(F("1.97")**2 < F("3.9"), "gap")
    require(sum(F(t)**2 for t in ("1.71", "1.51", ".30")) <
            3*F("1.34")**2, "short-time mean")
    require(2*(1-F(".99")**2)/3 > 4*F("1.34")**2*c, "transverse pair")
    gain = F(".99")*(F("1.97")-F("1.71"))**2/(2*F("1.97"))
    require(gain > F(".01")*F("1.34"), "large pair")
    x = series(I("1.25"), 1, 0)
    require((x*x).hi < F(".083") and (x*F(".322")).hi < F(".1"),
            "large-phase decay")
    mean2 = (F(".504")**2+(F(".25")+2*F(".083"))/F(".99"))/3
    require(4*mean2 < (1-F(".05")/F(".99"))**2, "large-phase mean")


def full():
    points = knots()
    data = {c: [0, 0, 0, 0] for c in points}
    for lo, hi in zip(points, points[1:]):
        for c, upper in zip((lo, hi), envelope(lo, hi)):
            data[c] = [max(a, b) for a, b in zip(data[c], upper)]
    cells = depth = 0
    for c in points:
        yes, n, h = certificate(data[c], stretch(c))
        require(yes, f"node {c}: {n} {h}")
        cells += n
        depth = max(depth, h)
    print("All", len(points), "envelope nodes certified. Triple cells", cells,
          "at maximum depth", depth)


if __name__ == "__main__":
    tails()
    full()
