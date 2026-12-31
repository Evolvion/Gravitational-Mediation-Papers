#!/usr/bin/env python3
"""Rational pulse bounds. Standard library only, no project imports or input files.

Tests the line geometry, not the full two-diamond optimum. All decisions about
dimensionless inequalities use exact fractions. Only printed SI examples use
floating point and CODATA central values.
"""
from fractions import Fraction as R
from math import comb, factorial, isqrt, pi, prod, sqrt, log


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def arctan_bounds(x):
    first = sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(34))
    return first, first + x**69/69


def pi_bounds():
    a, b = arctan_bounds(R(1, 5))
    c, d = arctan_bounds(R(1, 239))
    lo, hi = 16*a-4*d, 16*b-4*c
    u = 10**38
    return R(int(lo*u), u), R(int(hi*u)+1, u)


PL, PH = pi_bounds()


def exp_bounds(xlo, xhi):
    require(0 < xlo <= xhi <= 22, "exp argument")
    def series(x):
        t = R(1)
        for k in range(135, 0, -1):
            t = 1+t*x/k
        return t
    # After k=135 each ratio is below 1/5.
    lo, hi = series(xlo), series(xhi)+2*xhi**136/factorial(136)
    u = 10**35
    return R(int(lo*u), u), R(int(hi*u)+1, u)


def root_upper(r):
    u = 10**25
    return R(isqrt(int(r*u*u))+1, u)


def mul(p, q):
    out = [R(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def shift(p, q):
    return [sum(c*comb(j, k)*q**(j-k) for j, c in enumerate(p) if j>=k)
            for k in range(len(p))]


def deriv(p):
    return [i*c for i, c in enumerate(p) if i]


def integral(p, q):
    return sum(c*q**(i+1)/(i+1) for i, c in enumerate(p))


def odd_bose(p, fermi=False):
    # Integral of (p(t)-p(-t))/(exp(pi*t) +/- 1) from 0 to infinity.
    moments = [R(1, 6), R(1, 15), R(8, 63), R(8, 15)]
    require(len(p) <= 9, "moment order")
    return sum(2*c*moments[i//2]*(1-R(1, 2**i) if fermi else 1)
               for i, c in enumerate(p) if i%2)


def local_bounds(q):
    """The r=6 and r=7 clock transforms yield Bose and Fermi moments."""
    zl, zh = exp_bounds(PL*q, PH*q)
    f = mul([0,64,0,20,0,1], [q*q,-2*q,1])
    fq = shift(f, q)
    cm = odd_bose(deriv(fq))
    j = integral(f, q)+odd_bose(f)-odd_bose(fq)
    require(min(cm, j)>0, "Bose polynomial signs")
    cl, ch = 4*PL*cm, 4*PH*cm
    pl = cl/(zh-1)+4*PL**2*zl*j/(zh-1)**2
    ph = ch/(zl-1)+4*PH**2*zh*j/(zl-1)**2
    f = [R(v) for v in (225,0,259,0,35,0,1)]
    fq = shift(f, q)
    sm = fq[0]+odd_bose(deriv(fq), True)
    j = integral(f,q)+odd_bose(fq, True)
    require(min(sm, j)>0, "Fermi polynomial signs")
    sl, sh = 4*PL*sm, 4*PH*sm
    p6l = -sh/(zl-1)+4*PL**2*zl*j/(zh-1)**2
    p6h = -sl/(zh-1)+4*PH**2*zh*j/(zl-1)**2
    require(0 < p6l < p6h < sl and 0 < pl < ph < cl, "local bounds")
    # N^2 = (256 pi beta D / 7!)^2 z/(z-1)^2, z=exp(2*pi*beta).
    beta = q/2
    scale = 256*beta*prod(beta**2+k*k for k in (1,2,3))/factorial(7)
    nl = (scale*PL)**2*zl/(zh-1)**2
    nh = (scale*PH)**2*zh/(zl-1)**2
    return (pl, ph), (cl+pl, ch+ph), (p6l,p6h), (sl-p6h,sh-p6l), (nl, nh)


def bound_l(q):
    """Absolute upper bound on the same-site anomalous moment."""
    a, b = R("3.14"), R(22,7)
    require(a<PL<PH<b, "coarse pi bracket")
    poly = mul([2/a, 1], [64,0,20,0,1])
    poly = mul(poly, [1+b*q,b])
    left = mul(poly, [1+b*q,-b])
    right = mul(shift(poly,q), [1,b])
    z, _ = exp_bounds(a*q, a*q)
    return 4*(integral(left,q)+sum(c*factorial(i)/a**(i+1)
                                   for i,c in enumerate(right)))/z


def difference_moments(q, count):
    """Moments of t-t' against h(t)h(t') divided by N^2, via a direct convolution."""
    c, a = q.numerator, q.denominator
    seq = [1,c]
    for k in range(1, 2*count):
        seq.append(c*seq[-1]-k*(k+7)*a*a*seq[-2])
    moments = []
    for n in range(count):
        j = 2*n
        v = sum((-1)**k*comb(j,k)*comb(j+14,k+7)*seq[k]*seq[j-k]
                for k in range(j+1))
        moments.append(R((-1)**n*factorial(7)**2*v, a**j*factorial(j+14)))
    require(moments[0]==1, "difference normalization")
    return moments


def coeff(n, order):
    return R((n+1)*(n+2)*(3,2*n+3,2*n*n+6*n+3)[order],6)


def cross_bounds(moments, n2, xi, order=2):
    """Direct rational Taylor polynomial and an absolute two-endpoint tail."""
    require(xi>2, "spacelike ratio")
    n = len(moments)
    total = sum(v*coeff(j, order)/xi**(2*j) for j,v in enumerate(moments))
    require(total>0, "cross sign")
    # The ratio of tail majorants after removing (4/xi^2)^n is
    # at most 1, for each set of coefficients.
    tail = (coeff(n,order)*(4/xi**2)**n*128*256*36
            /prod(range(2*n+1, 2*n+9))/(1-4/xi**2))
    return 120*(total*n2[0]-tail)/xi**6, 120*(total*n2[1]+tail)/xi**6


def witness(d, p, q, x):
    """Finite raw coupling, no canonical-mode normalization assumed."""
    b = 2*p+2*root_upper(p*q)
    w = root_upper((3*q+6*b)**2+4*q*q)
    return x*d-x*x*(q*q/2+9*b*w)


def physical(beta, x, gap):
    # Numerical SI illustration. The mathematical pulse inequalities above
    # do not require a measurement of G, or a particular mass or time.
    mass, tp, c, mp = 1e-6, 1e-9, 299792458., 2.176434e-8
    a = .01*c*tp
    gamma = sqrt(5*pi/2*float(x))
    moment = gamma*mp*(c*tp)**2
    slope = 2*sqrt(36+4*float(beta)**2)
    curve = sqrt(16+4*float(beta)**2)*slope+12
    bound = 64/9+slope*.01*8/sqrt(7)*(6/7)**3+curve*.0001/2
    minimum = 3465/384*1.1**3*bound*moment/a**2
    v = moment*(2*sqrt(3)*float(beta)-.01*curve)/(1.1*a*mass*tp)
    trials = 9*log(120)/(8*float(gap)**2)
    print(f"  I*/[mP(cTp)^2]={gamma:.9g}, I*={moment:.9g} kg m^2")
    print(f"  sufficient mass={minimum:.9g} kg, mass-flow speed >= {v:.6g} m/s")
    print(f"  kinetic benchmark={mass*v*v/2:.6g} J, Hoeffding N/setting ~ {trials:.5g}")


def angular_identities():
    """Coefficients of 1, mu^2, mu^4 for the three real STF sectors."""
    for d2, dn2, grav, electric in (
        ((R(1,2),-1,R(1,2)), (1,-1,0), (0,0,1), (0,1,0)),
        ((0,2,-2), (R(1,2),R(1,2),0), (0,1,0), (R(3,2),R(-3,2),1)),
        ((R(1,3),-2,3), (R(1,3),1,0), (1,0,0), (-2,3,0)),
    ):
        polynomials = ((1,-2,1),(1,0,-1),(1,6,1))
        norms = (R(15,16),R(5,8),R(5,32))
        for j in range(3):
            tg = R(5,8)*(2*(j==0)-2*dn2[j]+R(1,2)*d2[j])
            te = R(5,4)*(dn2[j]-d2[j])
            for value,weights in ((tg,grav),(te,electric)):
                require(value==sum(weights[i]*norms[i]*polynomials[i][j]
                                   for i in range(3)), "polarization law")
    for h in ((3,0,0),(3,2,0),(3,6,2)):
        # Clear the ratio denominator in the absolute cross-moment tail.
        l = mul(mul(h,[10,2]),[9,2])
        r = mul(mul(shift(h,1),[3,1]),[2,4])
        require(all(a>=b for a,b in zip(l,r)), "geometric tail ratio")


def case(beta):
    q = 2*beta
    xi = R(21,10)
    p, Q, p6, Q6, n2 = local_bounds(q)
    moments = difference_moments(q, 130)
    g = cross_bounds(moments,n2,xi)
    em = cross_bounds(moments,n2,xi,1)
    emp = cross_bounds(moments,n2,xi-R(42,1000),1)
    print(f"beta={float(beta)}, xi_p=2.1")
    for label, (lo, hi) in zip(("P","Q","P6","Q6","M_G","|M_E|","|M_E| at 2.058"),
                                (p,Q,p6,Q6,g,em,emp)):
        print(f"  {label:15} {float((lo+hi)/2):.10g}  interval width {float(hi-lo):.3g}")
    if beta==R("2.35"):
        require(p[0]>R(".13462") and p[1]<R(".13463"), "P range")
        require(48427<Q[0] and Q[1]<48428, "Q range")
        require(p6[1]<R(".407") and Q6[1]<478142, "seventh-weight bounds")
        require(g[0]-p[1]>R(".07898"), "tensor excess")
        require(em[1]/p[0] < R(".780") and emp[1]<R(".1234"), "EM upper bound")
        l = bound_l(q)
        require(l<R("1.3"), "anomalous bound")
        sig = R(".012")
        require(sig**2>R(".01")**2+R(".011")**2/3, "variance budget")
        ps, qs = p[0]-sig*p6[1], Q[0]-sig*Q6[1]
        ls = l+sig*root_upper(p6[1]*Q6[1])
        require(ps>R(".1297") and qs>42000 and ls<R("6.6"), "smoothed local moments")
        require(ps>emp[1] and qs>p[1], "PPT signs and positive commutator")
        margin = (ps-emp[1])*(qs-emp[1])-(ls+p[1])**2
        require(margin>200, "smoothed EM partial transpose")
        print(f"  smoothed |l| < {float(ls):.5g}, PPT determinant margin > {float(margin):.6g}")
        upper = []
        for j in range(3):
            original = cross_bounds(moments,n2,xi,j)[1]
            close = cross_bounds(moments,n2,xi-R(".042"),j)[1]
            upper.append(original+R(8,49)*(close-original))
        c0,b1,a2 = upper
        xz = a2+R(3,2)*(b1+c0)
        zz = 3*b1+2*c0
        require(c0<R(".0841") and b1<R(".108") and a2<R(".2226"), "smoothed cross bounds")
        require(max(xz,zz)<R(".511"), "longitudinal EM cross")
        mis = R(".96")*R(".108")+R(".04")*R(".511")
        require(mis<R(".1242") and ps>mis, "alignment bound")
        margin = (ps-mis)*(qs-mis)-(ls+p[1])**2
        require(margin>180, "misaligned EM partial transpose")
        dgrav = R(".96")*g[0]-R(".04")*max(b1,c0)-p[1]
        tilted = witness(dgrav,R(".13463"),R(48428),R("2.30e-11"))
        require(dgrav>R(".0661") and tilted>R("7.6e-13"), "misaligned gravity")
        print(f"  sector bounds {[round(float(y),8) for y in upper]}")
        print(f"  <=20% off-axis amplitude, PPT margin > {float(margin):.6g}, excess > {float(tilted):.6g}")
        x = R("2.765e-11")
        gap = witness(R(".07898"),R(".13463"),R(48428),x)
        require(gap>R("1.09e-12"), "retuned witness")
        # Independent equal-magnitude free EM admixture. Worst relative sign.
        r = R(1,10)
        d = R(".07898")-r*(R(".13463")+R(".1234"))
        mixed = witness(d,(1+r)*R(".13463"),(1+r)*48428,R("1.5e-11"))
        require(mixed>R("3.9e-13"), "EM admixture")
        print(f"  10% matched EM admixture, excess > {float(mixed):.7g} (rounded)")
    else:
        require(p[1]<R(".00189") and Q[1]<193000 and g[0]-p[1]>R(".0186"),
                "original pulse")
        require(em[0]/p[1]>R("4.31"), "EM impostor")
        fake = witness(em[0]-p[1],p[1],Q[1],R("1.6e-13"))
        require(fake>R("5e-16"), "opposite-sign EM only")
        print(f"  EM only, opposite signs, excess > {float(fake):.7g} (rounded)")
        x = R("4.93e-13")
        gap = witness(R(".0186"),R(".00189"),R(193000),x)
        require(gap>R("4.58e-15"), "original witness")
    print(f"  g^2={float(x):.6g}, ideal gravitational excess > {float(gap):.8g} (rounded)")
    physical(beta,x,gap)


if __name__=="__main__":
    angular_identities()
    case(R("3.36"))
    case(R("2.35"))
    print("Rational dimensionless pulse checks passed. SI figures are illustrative.")
