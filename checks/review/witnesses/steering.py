"""Independent finite certificate of the biased all-POVM bounds.

Uses only this directory's bounds.py. It implements the proof inequalities
from Paper II in different variables, with a different physical grid, a
moment recurrence, a different grid of geometric tests, and exact integers.
No execution of or data from the paper's check scripts are required.
"""
from functools import lru_cache
from math import isqrt
from fractions import Fraction as F
from bounds import num, Box, S, ceil_div as up, expneg, elementary, pi

L = 10**10
N = 100
assert L % N == 0


@lru_cache(None)
def at(c):
    return expneg(c), elementary(c, "sin"), elementary(c, "cos")


def fields(lo, hi):
    """Values and curvatures by implicit differentiation of r/d and R²."""
    assert 0 < lo <= hi <= F(5, 4)
    a, b = at(lo), at(hi)
    x = Box(b[0].lo, a[0].hi)
    s = Box(a[1].lo, b[1].hi)
    c = Box(b[2].lo, a[2].hi)
    p, z = x*c, x*s
    dp, dz = -p-z, p-z
    ddp, ddz = 2*z, -2*p
    r, dr, ddr = (1-x**4)/2, 2*x**4, -8*x**4
    d, dd, ddd = 1-p*p, -2*p*dp, -2*(dp**2+p*ddp)
    v = r/d
    dv = (dr-dd*v)/d
    ddv = (ddr-ddd*v-2*dd*dv)/d
    R = (r*r+4*z*z).sqrt()
    R1 = (r*dr+4*z*dz)/R
    R2 = (dr*dr+r*ddr+4*(dz*dz+z*ddz)-R1*R1)/R
    h = 1/d.sqrt()
    h1 = -h*dd/(2*d)
    h2 = h*(3*(dd/d)**2/4-ddd/(2*d))
    out = [(p*v, ddp*v+2*dp*dv+p*ddv), (1-v, -ddv)]
    for sign in (1, -1):
        out.append((h*(R+sign*r)/2,
                    (h2*(R+sign*r)+2*h1*(R1+sign*dr)+h*(R2+sign*ddr))/2))
    return out


def grid():
    points = [F(".001")]
    while points[-1] < F(".12"):
        points.append(min(F(".12"), points[-1]*F("1.09")))
    for edge, step in [(".32", ".016"), (".59", ".03"), ("1.25", ".045")]:
        while points[-1] < F(edge):
            points.append(min(F(edge), points[-1]+F(step)))
    vals = [[f.hi for f, _ in fields(c,c)] for c in points]
    err = [[0]*4 for _ in points]
    for i, (a,b) in enumerate(zip(points, points[1:])):
        h = (b-a)/6
        for j in range(6):
            for k, (_, curvature) in enumerate(fields(a+j*h, a+(j+1)*h)):
                e = max(0, -curvature.lo)*(b-a)**2/8
                cap = up(e.numerator, e.denominator)
                for l in (i, i+1):
                    err[l][k] = max(err[l][k], cap)
    for c, ys, allowance in zip(points, vals, err):
        yield c, tuple(up((y+e)*L, S) for y,e in zip(ys, allowance))


def sphere(a, b, c):
    """Bound E sqrt(a² n1² + b² n2² + c² n3²) from above.

    With A=a²-b², B=a²-c², coefficients h_j of
    [(1-Az)(1-Bz)]^(-1/2) satisfy a second-order recursion.
    u_j = 2^j j! h_j, E[(A n2²+B n3²)^j]=u_j/(2j+1)!! .
    All terms in 1-sqrt(1-x) are positive. Keep 120 terms exactly.
    """
    assert a >= b >= c > 0
    D = a*a
    A, B = D-b*b, D-c*c
    prev, now = 0, 1
    total, den, coeff = 0, 1, 1
    for j in range(120):
        prev, now = now, (2*j+1)*(A+B)*now-4*j*j*A*B*prev
        coeff *= max(1,2*j-1)
        factor = (2*j+2)*(2*j+3)*D
        total = total*factor + coeff*now
        den *= factor
    return up(a*(den-total), den)


def ring(b, c):
    """Lower bound by the exact circle moments with geometric remainder."""
    h = num(F(b*b-c*c, b*b))
    total, term = num(1), h/4
    for j in range(1,145):
        total = total-term
        term = term*h*(4*j*j-1)/(2*j+2)**2
    return b*(total-term/(1-h)).lo//S


def bands():
    """Lower and upper integral bounds for I_s, at a new set of belt widths."""
    p = pi()
    for j in range(44):
        s = num(F(j,50))
        value, term = s, s**3/6
        for n in range(1,80):
            value -= term
            term = term*s*s*(2*n-1)*(2*n+1)/((2*n+2)*(2*n+3))
        low = value-term/(1-s*s)
        yield j*(L//50), low.lo*L//S, (1-4*value/p).lo*L//S


BANDS = tuple(bands())
assert all(area >= 0 and cap >= 0 for s,area,cap in BANDS)


def pair_threshold(m, bonus, bias, nu, ring_mean, large, mid, small):
    # goal (L²-width²)*p >= offset - price*d, all terms scaled to L³.
    rules = [(L*L-s*s,2*(m+bonus)*L*L,2*ring_mean*area) for s,area,_ in BANDS]
    for j in range(22,40):
        s = j*(L//40)
        # Exact second moment on the opposing caps, rounded upward.
        J = L*L+s*L+s*s
        M = 2*large**2*J+(mid**2+small**2)*(3*L*L-J)
        cap = isqrt(M//(6*L*L))+1
        rules.append((L*L-s*s, 2*(m+bonus)*L*L, 2*(m*L-(L-s)*cap)))
    width = L//N
    g = nu*nu-L*L
    def allowed(d):
        shift = up(bias*d, L)
        cover = []
        for coef, base, price in rules:
            target = up(base-price*d, coef)
            assert target > 0
            if target*g >= shift*nu*L:
                need = target**2+up(shift**2*nu**2, g)
            else:
                need = (shift+up(target*L,nu))**2
            free = L*L-need-up(width**2,4)
            if d == L:
                cover.append(L if free>=0 else -1)
            else:
                cover.append(free*L//(L*L-d*d))
        return cover
    thresholds = []
    left = allowed(0)
    for j in range(1,N+1):
        right = allowed(j*width)
        thresholds.append(min(L, max(map(min, left, right))))
        left = right
    return thresholds


def gram_coeffs(d, t):
    """Form P0,Q0 directly as linear combinations of the three directions.
    Squared lengths are affine in their half-shifted dot products (x,y,z).
    All three coefficients of a direction have denominator 4*L².
    """
    mid = L*(L-d)+2*t*d
    def gram(a, b, c):
        return ((2*(a*a+b*b+c*c)-(a+b+c)**2)*L, 4*a*b, 4*b*c, 4*a*c)
    return (gram((t-L)*(L-d), -mid, (2*L-t)*(L+d)),
            gram(-(L+t)*(L-d), mid, t*(L+d)))


def lower_length(square, shift, nu):
    small = isqrt(square)
    g = nu*nu-L*L
    if small*g < shift*nu*nu:
        return nu*(small-shift)//L
    return isqrt(small*small-up(shift*shift*nu*nu,g))


def regions(X, Z):
    # Split the truncated simplex with barycentric cuts at 1/2, in exact
    # rational coordinates, increasing it by at most 1 lattice unit.
    x, z = X-X%2, Z-Z%2
    base = [(x,x,z), (L-x-z,x,z), (x,L-x-z,z), (x,x,L-2*x)]
    midpoint = {}
    for i,v in enumerate(base):
        for j,u in enumerate(base[:i]):
            midpoint[(j,i)] = tuple((a+b)//2 for a,b in zip(u,v))
    yield tuple(midpoint.values())
    for i,v in enumerate(base):
        yield (v, *(m for pair,m in midpoint.items() if i in pair))


def certify(data, nu, bonus=0):
    bias, sense, transverse_a, transverse_b = data
    assert nu > L and min(data)>0
    axes = sorted((up(nu*sense,L),transverse_a,transverse_b),reverse=True)
    m, low = sphere(*axes), ring(*axes[1:])
    level = 2*(m+bonus)
    if level >= L or low <= 0:
        return False, ("means", m, low)
    limits = pair_threshold(m,bonus,bias,nu,low,*axes)
    X = min(limits)
    if X <= 0:
        return False, ("pair", X)
    if 3*X >= L:
        return True, (0,0)
    simple = []
    extra = []
    for s,area,e in BANDS[:37]:
        gain = 2*low*area//L
        s2 = s*s//L
        assert s*s == s2*L
        simple.append((L-s2,e,gain))
        if s:
            simple.append((e,L-s2,gain))
        if s and 2*s2<L:
            extra.append((s2,gain))
    count, deepest = 0,0
    def solve(vertices, a,b,c,d,depth):
        nonlocal count, deepest
        error = up((b-a)**2+4*(d-c)**2,16)
        pts = []
        for hinge in (a,b):
            for t in (c,d):
                pc,qc = gram_coeffs(hinge,t)
                pshift = up(bias*hinge*(L-t), L*L)
                qshift = up(bias*hinge*t,L*L)
                for x,y,z in vertices:
                    p2 = (pc[0]+x*pc[1]+y*pc[2]+z*pc[3])//(16*L**3)-error
                    q2 = (qc[0]+x*qc[1]+y*qc[2]+z*qc[3])//(16*L**3)-error
                    if p2 < 0 or q2 < 0:
                        break
                    pts.append((lower_length(p2,pshift,nu),
                                lower_length(q2,qshift,nu),hinge,hinge*(L-t)//L))
        def sufficient():
            if len(pts) != 4*len(vertices):
                return False
            goal = L*level
            for k,l,g in simple:
                if all(k*p+l*q+g*u >= goal for p,q,u,_ in pts):
                    return True
            for s2,g in extra:
                k = L-up((L+d)*s2,L)
                l = L+(L-d)*s2//L
                if k>=0 and all(k*p+l*q+g*v >= goal for p,q,_,v in pts):
                    return True
            return False
        if sufficient():
            count += 1
            deepest = max(deepest,depth)
            return True
        if depth>=12:
            return False
        if (b-a) > (d-c):
            mid = (a+b)//2
            return (solve(vertices,a,mid,c,d,depth+1) and
                    solve(vertices,mid,b,c,d,depth+1))
        mid = (c+d)//2
        return (solve(vertices,a,b,c,mid,depth+1) and
                solve(vertices,a,b,mid,d,depth+1))
    for j in range(0,N,4):
        Z = min(limits[j:j+4])
        if 2*X+Z >= L:
            continue
        for verts in regions(X,Z):
            if not solve(verts,j*(L//N),(j+4)*(L//N),0,L,0):
                return False, ("triple", j, count)
    return True,(count,deepest)


def choice(c):
    if c < F("0.1"):
        return up((num("1.02") / num(c).sqrt()).hi*L,S)
    z = 1+num(".22")*expneg((c-F(".1"))*F("1.55"))/num(c)
    # Any individual stretch that passes the inequalities is sufficient.
    if F(".23") <= c <= F(".32"):
        z += num(".04")
    elif c == F(".35"):
        z += num(".02")
    elif F(".5") <= c <= F(".59"):
        z -= num(".015")
    return up(z.hi*L,S)


def verify():
    major = sphere(805*L//1000,380*L//1000,185*L//1000)
    assert major < 499*L//1000
    print("Normal-form mean upper bound", major/L)
    ok, stats = certify((190*L//1000,462*L//1000,681*L//1000,175*L//1000),
                        109*L//100,436*L//100000)
    assert ok, stats
    print("Neighborhood cells and depth", stats)
    cells = depth = points = 0
    for c, data in grid():
        nu = choice(c)
        ok, stats = certify(data,nu)
        assert ok, (float(c),data,nu,stats)
        cells += stats[0]
        depth = max(depth,stats[1])
        points += 1
    print("Balanced nodes, cells and depth",points,cells,depth)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    verify()
