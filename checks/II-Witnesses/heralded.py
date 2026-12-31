"""Finite certificates for the controlled optimum and two-pair Bell tests.

Only integers and fractions enter the bounds. I from certify.py rounds
interval endpoints outwards on a grid of spacing 10^-48.
"""
from fractions import Fraction as F
from math import comb, factorial

from certify import I, require


def atanh(x):
    """Odd series on [0,1/3], with a geometric remainder."""
    require(0 <= x.lo and x.hi <= F(1, 3), "atanh range")
    total, power = I(0), x
    for j in range(1, 60, 2):
        total += power / j
        power *= x.square()
    return total + I(0, (power / (61 * (1 - x.square()))).hi)


def optima():
    r, h = I(2).root(), I(5).root()
    S3 = ((7 + 3*h)/4).root()
    s3 = (S3-1)/(S3+1)
    alpha = ((1-s3)/(2*s3)).square()
    alpha.fit(F(4, 3), F(7, 5), "first barrier strip")
    p, q = (2+r)*(h-1)/4, (2+r)*(h+1)/4
    # Compare arctanh(s4) directly with two rational endpoints.
    a4 = atanh(s3) + (p*atanh(1/(4*p-1)) - q*atanh(1/(4*q+1)))/(p+q)
    s4 = I(".32434110703282168", ".32434110703282169")
    require(atanh(I(s4.lo)).hi < a4.lo <= a4.hi < atanh(I(s4.hi)).lo,
            "full-rank optimum")
    s3.fit(".29854824415270167", ".29854824415270168", "rank-three optimum")
    w = 1 - 1/r
    test_spin(s3, s4, alpha, w)
    require((S3*(1-4*w/3)).lo > 1, "positive L_i - 1")
    require((w*(3*S3/2+F(4, 5))).lo > 1, "minus-block comparison")
    def slope(a):
        return 1+(1-a)/(a*(2-a)).root()
    require(slope(2*w/3).hi < 2*slope(2*w).lo, "plus-block slope ratio")
    for rank, s in ((3, s3), (4, s4)):
        print(f"Rank <= {rank}: concurrence {s.show(17)}, negativity {(s/2).show(17)}")
    a = (1+s3)/2
    P = a.square()+(1-a).square()
    S = 2*r*a.square()/P
    overall = 2+P*(S-2)
    print("Triplet limits P, S, all attempts", *(z.show(14) for z in (P, S, overall)))
    require(S.lo > F("2.18953") and overall.lo > F("2.10321"), "triplet pairs")


def test_spin(s3, s4, alpha, w):
    """Uniform coefficient and a finite box excluded only by the joint test."""
    data = [F(".66"), F(".54"), F(".44")]
    center = (sum(data)-1)/2
    require(center == F(".32") and center < s4.lo, "fidelity alone")
    weights = [(1+center)/2]+[(d-center)/2 for d in data]
    require(sum(weights) == 1 and min(weights) > 0, "physical Bell mixture")
    norm = sum(d*d for d in data)
    coefficient = 2*(alpha-1)
    require(coefficient.lo > F(".7601") and norm+coefficient.hi*center**2 < 1,
            "uniform quadratic alone")
    lower = [x-F(".001") for x in data]
    x, measured = (sum(lower)-1)/2, sum(z*z for z in lower)
    require(x == F(".3185") and measured == F(".917523"), "box lower endpoints")
    require(s3.lo > F(".298") and s3.hi < F(".2986"), "rank-three bracket")
    require((x-s3.hi)/(1-s3.lo**2) > F(".0218"), "spin inverse lower")
    a, b = F(".275"), F(".5")
    qa, qb = F("4.73"), F("3.62")
    for v, flo in ((a, qa), (b, qb)):
        require((2-v)/w.hi-1-2*v*v > flo, "Q endpoint")
    chord = (b-a)*((2*a+b)/qa+(a+2*b)/qb)/6
    require(chord < F(".0216"), "chord upper")
    limit = 1+2*x*x-F(2, 3)*(1-x)**2*(1-a*a)
    require(limit < F(".9167") < measured, "joint exclusion")
    print("Three-spin example +/- .001: squared norm >=", measured,
          "allowed <", limit, "quadratic coefficient", coefficient.show(12))


def check_trial_counts():
    """Enclose the independent-trial ceilings in Paper II, Appendix H."""
    # log 2 = log(3/2) + log(4/3), with both series inside the allowed range.
    log2 = 2*(atanh(I(F(1, 5))) + atanh(I(F(1, 7))))
    log100 = 6*log2 + 2*atanh(I(F(9, 41)))   # 100/64 = 25/16
    log600 = 9*log2 + 2*atanh(I(F(11, 139)))  # 600/512 = 75/64
    for gap, n in ((".03062", 628703), (".01092", 4943225),
                   (".005878", 17060687)):
        (128*log100/F(gap)**2).fit(n-1, n, "all-attempt CHSH count")
    (2*10**6*log600).fit(12793859, 12793860, "simultaneous spin count")
    print("Appendix H: CHSH attempts 628703, 4943225, 17060687. "
          "Signed spin estimates: 12793860 per axis.")


def polynomial(u, v):
    """Unscaled P in Paper II, Appendix D, evaluated with outward rounding."""
    t = (1-u)/2
    delta = t*v/3
    x, E = (1+t)/3 + delta, (1+2*t.square())/3
    r = I(2).root()/2
    c, a = 2-t, 3*(1-r)
    L = (7 + 3*I(5).root() + u)/4
    G, J = c-a*x, c-a*E
    return ((L*G.square() - J.square())*(L-x.square())
            - L*(2*J-2*x*G+(t-delta)*(c*r-a*delta)).square())


def lagrange(n):
    """Bernstein coefficients of each Lagrange basis polynomial at j/n.

    Substitute z = X/(1+X), multiply by (1+X)^n and divide
    the coefficient of X^i by binom(n,i).
    """
    basis = []
    for j in range(n+1):
        poly = [F(1)]
        for k in range(n+1):
            if k != j:
                poly = [((n-k)*a-k*b)/(j-k)
                        for a, b in zip([0]+poly, poly+[0])]
        basis.append([a/comb(n, i) for i, a in enumerate(poly)])
    return basis


def bernstein():
    m, n = 6, 4
    A, B = lagrange(m), lagrange(n)
    nodes = [(k, l, polynomial(I(k)/m, I(l)/n))
             for k in range(m+1) for l in range(n+1)]
    table = []
    for i in range(m+1):
        row = []
        for j in range(n+1):
            b = sum(p*(A[k][i]*B[l][j]) for k, l, p in nodes)
            if (i, j) == (0, 0):
                # Exact zero by 4 L^2 - 14 L + 1 = 0, as shown in the text.
                require(b.lo <= 0 <= b.hi, "constant coefficient")
                row.append(0)
            else:
                require(b.lo > 0, f"Bernstein coefficient {i},{j}")
                row.append((1000*b.lo)//1)
        table.append(row)
    print("Bernstein lower bounds (thousandths)")
    for row in table:
        print(*row)


# Gaussian integers keep the 100 Horner steps exact with a common denominator.
def mul(x, y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def add(*xs):
    return tuple(map(sum, zip(*xs)))


def conj(x):
    return x[0], -x[1]


def times(a, x):
    return a*x[0], a*x[1]


def two_pairs():
    n = 999                          # k = n/1000
    D = 5*n
    sites = range(4)
    za, zb = (1, 1, -1, -1), (1, -1, 1, -1)
    h = (0, 0, 0, -2)                # scalar removed from H

    def diag(a, b):
        x, y = za[a]-za[b], zb[a]-zb[b]
        return (-2*(n*(x+y)**2+(1000-n)*(x*x+y*y)), -8*n*(h[a]-h[b]))

    def generator(Z, a, b):
        return add(mul(diag(a, b), Z[a][b]),
                   *(mul((0, 2*n), Z[a][b ^ j]) for j in (1, 2)),
                   *(mul((0, -2*n), Z[a ^ j][b]) for j in (1, 2)))

    for a in sites:
        for b in sites:
            x, y = diag(a, b)
            require(abs(x)+abs(y)+8*n <= 12*D, "scaled row norm")
    v = [(10, 0), (3, -3)]
    ket = [mul(x, y) for x in v for y in v]
    initial = [[mul(x, conj(y)) for y in ket] for x in ket]
    Z, den = initial, 1
    for m in range(100, 0, -1):
        den *= m*D
        Z = [[add(times(den, initial[a][b]), generator(Z, a, b))
              for b in sites] for a in sites]

    f = [[(7, 0), (0, -1)], [(1, 0), (-12, -4)]]
    def gram(a, b):
        return add(*(mul(conj(row[a]), row[b]) for row in f))
    x, y = 169-gram(0, 0)[0], 169-gram(1, 1)[0]
    require((x, y, x*y-mul(gram(0, 1), gram(1, 0))[0]) == (119, 8, 687),
            "filter contraction")
    K = [[mul(f[a//2][b//2], f[a%2][b%2]) for b in sites] for a in sites]
    den *= 118**2 * 13**4

    def item(a, b):
        z = add(*(mul(mul(K[a][c], conj(K[b][d])), Z[c][d])
                  for c in sites for d in sites))
        return F(z[0], den)

    tail = F(12**101*102, factorial(101)*90)
    require(tail < F("1.2e-51"), "Taylor error")
    # Trace norm <= 2 * Frobenius norm <= 8 * maximum entry.
    # Each observable below has operator norm one, including U - w.
    err = I(-8*tail, 8*tail)
    a = item(1, 1)+item(2, 2)+err
    b = item(0, 0)+item(3, 3)+err
    c = 2*item(1, 2)+err
    t, U, w = a+b, (a+c)/2, (a-c)/2
    P = a.square()+b.square()
    score = 2*I(2).root()*c.square()/P
    overall = 2 + P*(score-2)
    for name, val, bound in (("t", t, ".197401665584"), ("U", U, ".120555842505"),
                             ("w", w, ".000163829707"), ("P", P, ".0204533673"),
                             ("CHSH", score, "2.0043590685"),
                             ("all attempts", overall, "2.0000891576")):
        require(val.lo > F(bound), name)
        print(f"Two pairs {name} {val.show(14)}")


def repeated_filter(n, reset, bounds):
    """13 steps in the six real Bell coordinates, k=n/1000."""
    h, e, b, d = 9*(1000+n), 9*(1000-n), 4*n, 36*n
    require(0 < n <= 1000 and 4*max(2*h+2*b, 9*n+9000+2*b) <= 5*d, "row bound")

    def gen(p, q, r, w, x, y):
        return (h*(r-p)-2*b*y, e*(w-q)+2*b*y, h*(p-r), e*(q-w),
                -9*n*y-9000*x, 9*n*x+b*(p-q)-9000*y)

    v, den = (1, 1, 0, 0, 1, 0), 2
    for step in range(13):
        out, factor = v, 1
        for j in range(40, 0, -1):
            factor *= j*d
            out = tuple(factor*u+z for u, z in zip(v, gen(*out)))
        v, den = out, den*factor
        if step >= 8:
            continue
        p, q, r, w, x, y = v
        a, b0, c, base = 101, 20, 99, 121**2
        u = a*a*p+b0*b0*q+2*a*b0*x
        z = a*a*q+b0*b0*p+2*a*b0*x
        j = (a*a+b0*b0)*x+a*b0*(p+q)
        loss = base*(p+q+r+w)-u-z-c*c*(r+w)
        require(loss >= 0, "filter probability")
        addback = loss if reset else 0
        v = (2*u+addback, 2*z+addback, 2*c*c*r, 2*c*c*w, 2*j+addback, 2*c*c*y)
        den *= 2*base

    # Telescoping recursion in trace norm. All physical intermediate
    # subnormalized states have every coordinate bounded by one.
    bound = F(5, 4)
    tail = bound**41 / (factorial(41)*(1-bound/42))
    # Approximate intermediate inputs have trace norm at most 1+previous
    # error. A computed single-step error is bounded by 6*tail times this.
    err = F(0)
    for _ in range(13):
        err += 6*tail*(1+err)
    require(err < F("3e-44"), "thirteen-step error")
    p, q, r, w, _, _ = v
    delta = I(-err, err)
    even, odd, diff = (I(F(t, den))+delta for t in (q+w, p+r, q-w))
    prob = even.square()+odd.square()
    S = 2*I(2).root()*diff.square()/prob
    values = (prob, S, 2+prob*(S-2))
    for value, lower in zip(values, bounds):
        value.fit(F(lower), F(lower)+F(1, 10**6), "fixed-time witness")
    print(f"Eight filters k={n}/1000 reset={reset}: P, S, all attempts",
          *(z.show(12) for z in values))


if __name__ == "__main__":
    optima()
    check_trial_counts()
    bernstein()
    two_pairs()
    repeated_filter(999, True, (".525711", "2.011182", "2.005878"))
    repeated_filter(999, False, (".051948", "2.053538", "2.002781"))
    repeated_filter(996, False, (".051616", "2.007044", "2.000363"))
