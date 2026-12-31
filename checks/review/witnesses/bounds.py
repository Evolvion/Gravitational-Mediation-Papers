"""Integer outward bounds for continuous optimizations and examples.
Only the Python standard library is needed. No import from the paper.
"""
from fractions import Fraction as F
from math import isqrt, factorial

S = 10**38
assert 2**52*S < factorial(52)


def ceil_div(a, b):
    return -((-a)//b)


class Box:
    """Fixed lattice closed intervals. The raw constructor takes scaled ints."""
    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    def __add__(self, y):
        y = num(y)
        return Box(self.lo + y.lo, self.hi + y.hi)
    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-num(y))

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = num(y)
        p = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Box(min(p)//S, ceil_div(max(p), S))
    __rmul__ = __mul__

    def __truediv__(self, y):
        y = num(y)
        assert y.lo > 0
        return self*Box(S*S//y.hi, ceil_div(S*S, y.lo))

    def __rtruediv__(self, y):
        return num(y)/self

    def sqrt(self):
        assert self.lo >= 0
        return Box(isqrt(self.lo*S), isqrt(self.hi*S)+1)

    def __pow__(self, n):
        assert type(n) is int and n >= 0
        acc = num(1)
        for _ in range(n):
            acc = acc*self
        return acc

    def fits(self, low, high):
        assert F(low)*S < self.lo <= self.hi < F(high)*S, (self, low, high)

    def __repr__(self):
        def label(value):
            whole, tail = divmod(abs(value), 10**22)
            return ("-" if value < 0 else "")+f"{whole}.{tail:022d}"
        return "["+label(self.lo//10**16)+", "+label(ceil_div(self.hi,10**16))+"]"


def num(x):
    if isinstance(x, Box):
        return x
    v = F(x)*S
    return Box(v.numerator//v.denominator, ceil_div(v.numerator, v.denominator))


def hull(a, b):
    return Box(min(a.lo, b.lo), max(a.hi, b.hi))


def elementary(x, name):
    """Horner evaluation at 52 terms, followed by a Taylor error enclosure."""
    x = num(x)
    assert 0 <= x.lo and x.hi <= 2*S
    # exp(-x), sin(x), cos(x) have derivatives bounded by one on [0,2].
    # Taylor remainder through degree 51 is below one lattice unit.
    v = num(0)
    for k in range(51, -1, -1):
        coeff = {"exp": (1, -1, 1, -1), "sin": (0, 1, 0, -1),
                 "cos": (1, 0, -1, 0)}[name][k % 4]
        v = coeff + x*v/(k+1)
    return Box(v.lo-1, v.hi+1)


def expneg(x):
    x = num(x)
    if x.hi > 2*S:
        return expneg(x/2)**2
    return elementary(x, "exp")


def pi():
    def atan(n):
        partial = sum(F((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(32))
        return hull(num(partial), num(partial+F(1,65*n**65)))
    return 16*atan(5)-4*atan(239)


def curve(c, herald):
    # Differentiate the two negativity formulas in numerator-denominator
    # form, without the logarithmic derivatives used in the paper.
    c = num(c)
    b = expneg(2*c)
    s, co = elementary(c, "sin"), elementary(c, "cos")
    r, rp = (1-b*b)/2, 2*b*b
    R = (r*r+4*b*s*s).sqrt()
    Rp = (2*r*rp+8*b*s*(co-s))/(2*R)
    if not herald:
        return (R-r)/4, (Rp-rp)/4
    P = (R*R+2*(1-b)**2).sqrt()
    Pp = (2*R*Rp+8*b*(1-b))/(2*P)
    return (R-r)/(2*(P+r)), ((Rp-rp)*(P+r)-(R-r)*(Pp+rp))/(2*(P+r)**2)


def peaks():
    for herald, known_phase, known_value in (
            (False, ".74746242798787", ".08128964807015"),
            (True, ".52921436720685", ".09239880417361")):
        a, b = F(1,4), F(1)
        for _ in range(80):
            m = (a+b)/2
            derivative = curve(m, herald)[1]
            if derivative.lo > 0:
                a = m
            else:
                assert derivative.hi < 0
                b = m
        x = hull(num(a), num(b))
        value = curve(x, herald)[0]
        x.fits(known_phase, F(known_phase)+F(1,10**14))
        value.fits(known_value, F(known_value)+F(1,10**14))
        print("filtered" if herald else "raw", x, value)
    for c, maximum in [(num(1), "2.52"), (num("1.4"), "4.5")]:
        b = expneg(2*c)
        s, co = elementary(c, "sin"), elementary(c, "cos")
        sh, ch = (1/b-b)/2, (1/b+b)/2
        (b*(sh/s)**2).fits(0, maximum)
        if c.lo == S:
            ((2*ch/sh-co/s)/c).fits(0, "1.45")
        else:
            G = 1+(ch-1)/(s*s)
            ((1-1/G)*(sh/(ch-1)-co/s)/c).fits(0, ".61")
    for j, l in [(num("1.5"), num("1.5")), (num(".9"), num("2.75"))]:
        f = ((j+2).sqrt()-j.sqrt())/(2*((j+4*l).sqrt()+j.sqrt()))
        f.fits(0, ".09")
    b = expneg("2.4")
    (2*(1+b*((1/b-b)/2)**2).sqrt()-2).fits("1.8", 5)
    b = expneg("2.18")
    sh, ch = (1/b-b)/2, (1/b+b)/2
    (sh/num("2.18")).fits(2, 3)
    ch.fits(4, "4.5")
    (sh/num("2.18")-(ch-1)/2).fits(".25", 1)


def bell():
    k, p, q = num(".999"), num(1)/6, num(5)/6
    L = (40*pi()/k).sqrt()
    d = L/40
    D = expneg(d*d/2)
    E = sum(expneg((1-k)*L*y+d*d/8) for y in (L-d/2, L+d/2))/2
    c = num(2).sqrt()/2
    H = q*q-q*(1-D)/2
    beta = 2*((1+c)*H-c*(p-q)**2+c*2*p*q*E)
    beta.fits("2.03062307307017", "2.03062307307019")
    # Jensen on the two exchange attenuation exponents works over the
    # whole region C >= 1, j >= 40 C, C j (1-k) <= 1/25.
    common = expneg(pi()/k*(num(1)/25+num(1)/320))
    uniform = 2*((1+c)*H-c*(p-q)**2+c*2*p*q*common)
    uniform.fits("2.030622649","2.030623")
    print("uniform CHSH lower expression", uniform)
    A, B = (1+c)*q*D, 4*c*p*q*E
    leakage = 4*c*p*q*expneg(120)
    u = num(1)/20
    ((k-6*u*u)*L*(L-d/2)).fits(120, 130)
    eps = 2*u*u*pi()/k
    eps.fits(0, ".015724")
    ((L+d/2)**2/(3*(1-num(".0001"))*u*u)).fits(17195, 17196)
    R = num(10000)
    ((1+u)**2+(R-num(".00005625"))**2-R*R).fits(-1, 0)
    finite = beta-A*q*(1-elementary(".015724", "cos"))-leakage
    finite.fits("2.03048", "2.03049")
    def degraded(phase):
        co, extra = elementary(".03", "cos"), elementary(phase, "cos")
        return (beta-A*(1-num(".995")*(p*co+q*extra))
                -B*(1-num(".995")**2*co)-leakage-num(".008"))
    degraded(".03").fits("2.01159", "2.01160")
    degraded(".045724").fits("2.01092", "2.01093")
    for penalty in (num(".01790")*(A+B), (1-elementary(".1894", "cos"))*(A+B),
                    num(".003827")*8, num(".005413")*4*num(2).sqrt(),
                    (1-(1-2*num(".003784"))**2)*beta):
        (beta-penalty-leakage).fits(2, "2.001")
    print("ideal", beta, "rigid lower expression", finite, "degraded", degraded(".045724"))
    for k, a, limit in [(num(".9981"), num(1)/8, "2.00263"),
                        (num(".998"), num(9)/80, "2.000048")]:
        b = num(1)/8
        L = (43*pi()/k).sqrt()
        d = L/43
        D = expneg(d*d/2)
        E = sum(expneg((1-k)*L*y+d*d/8) for y in (L-d/2,L+d/2))/2
        H = (1-b)*(1-2*a+D)/2
        X = 2*(a*(1-a)*b*(1-b)).sqrt()*E
        beta = 2*(H+(868*(H-(2*a-1)*(2*b-1))+765*X)/1157)
        beta.fits(limit, "2.01")
        print("smaller overlap", k, beta)


def jump():
    # Bound perturbations from first principles, then evaluate the whole
    # rational affine box of possible real entries at its 16 vertices.
    import itertools
    phase2 = 16*pi()/10**8
    leakage = 2*num(204).sqrt()*expneg("12.5")
    assert leakage.hi < num(F(1,576)).lo
    eps = num(1)/(576*6)+153*phase2
    eps.fits("0.00036", ".00037")
    cells = [(2,100),(1,101),(1,101),(0,102)]
    alice = [(1,50),(1,50),(0,51),(0,51)]
    for i, j in itertools.combinations(range(4), 2):
        def squared_difference(col):
            a, b = alice[i][col], alice[j][col]
            u, v = cells[i][col], cells[j][col]
            return F((a*v-b*u)**2,u*v) if u*v else F(0)
        a, b = map(squared_difference,(0,1))
        assert 4-a-b >= 0 and (4-a-b)**2 >= 4*a*b
    def kron(a):
        return [[a[i//2][j//2]*a[i%2][j%2] for j in range(4)] for i in range(4)]
    filt = kron([[12,-9],[0,4]])
    def effect(mat):
        return [[sum(filt[u][i]*mat[u][v]*filt[v][j]
                     for u,v in itertools.product(range(4),repeat=2))
                 for j in range(4)] for i in range(4)]
    effects = [effect(kron([[1,0],[0,1]])),effect(kron([[-1,3],[3,1]])),
               effect([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]])]
    def overlap(i, j):
        summands = (num(x*y).sqrt() for x,y in zip(cells[i],cells[j]))
        return expneg((102-sum(summands))/6)
    x,y,z = overlap(0,1), overlap(0,3), overlap(1,3)
    for signs in [(0,)*4, *itertools.product((-1,1),repeat=4)]:
        dx,dy,dz,dr = (num(".00037")*s for s in signs)
        r, s, t, u = x+dx, y+dy, z+dz, 1+dr
        mat = [[1,r,r,s],[r,1,u,t],[r,u,1,t],[s,t,t,1]]
        D,J,K = (sum(m[i][j]*mat[j][i] for i,j in itertools.product(range(4),repeat=2))
                 for m in effects)
        prob = D/(4*16**4)
        beta = (3*J+20*K)/(5*num(13).sqrt()*D)
        prob.fits(".00467", ".00511")
        beta.fits("2.04499", "2.2")
        if not any(signs):
            prob.fits(".00488902072", ".00488902073")
            beta.fits("2.10121858552", "2.10121858554")
            print("jump perturbation", eps, "nominal", prob, beta)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    peaks()
    bell()
    jump()
