#!/usr/bin/env python3
"""Independent, standard-library checks of selected statements of Paper III."""

from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from math import factorial, isqrt
from random import Random


def require(test, note):
    if not test:
        raise ArithmeticError(note)


def w(l):
    return F((l + 1) * (l + 2), 2 * (2 * l + 1)) if l >= 1 else F(0)


def last_pivot(x, cutoff=24):
    """LDL on the even chain, before the final Schur tail correction."""
    p = F(1)
    for n in range(0, cutoff + 1, 2):
        require(p > 0, "earlier pivot")
        p = 2 * (2*n+1) * x - w(n+1) - w(n-1) - w(n-1)**2 / p
    return p


def check_limit():
    lo = F("0.63617486527514")
    hi = F("0.63617486527515")
    n = 24
    require(last_pivot(lo, 18) < 0, "variational lower bound")
    correction = w(n+1)**2 / (2 * (2*n+5) * (hi-F(1,2)))
    require(last_pivot(hi, n) > correction, "infinite Schur upper bound")
    # Tail norm from 2(x-y)^2 <= 4(x^2+y^2). For n>=2, the
    # numerator of 2n+1-2(w_{n-1}+w_{n+1}) is positive.
    require(2*w(2) <= 3, "odd start")
    print("0.63617486527514 < C* < 0.63617486527515  (13 even coordinates + tail)")


def primitive(x, a, b):
    """Primitive of the signed retarded shell response at fixed distance."""
    # Use x*0 and integer 0 to support Fraction inputs.
    def term(s):
        return (max(0, x+s)**2 - max(0, x-s)**2)/(4*s)
    if x <= -b or x >= b:
        return x*0
    return term(a) - term(b)


def shell(u, a, b):
    """(signed T W_AB^tau = -4 Theta, resolved noise) in units G_N m^2/(cD).

    u=cT-D. The plotted phase magnitude takes the absolute value.
    Integrate the two radial shells by exact piecewise Simpson quadrature.
    """
    def avg(r, absolute):
        def f(t):
            y = primitive(t, a, b)
            if absolute:
                return -y if t <= 0 else y+(b-a)/2
            return y
        start, end = u-r, u+r
        knots = [start] + [t for t in (-b,-a,0,a,b) if start<t<end] + [end]
        return sum((y-x)*(f(x)+4*f((x+y)/2)+f(y))/6
                   for x,y in zip(knots,knots[1:]))/(2*r)
    return avg(a,False)-avg(b,False), avg(a,True)+avg(b,True)


def check_shells():
    for a,b in [(F(1,2),F(1)),(F(3,10), F(11,10)),(F(9,10),F(1))]:
        require(shell(F(0),a,b)==(-(b-a)**2/(6*b),(b-a)/2), "front shell")
        require(shell(-2*b,a,b)==(0,0), "early shell")
        require(shell(2*b,a,b)==(0,b-a), "late shell")
        for j in range(65):
            t=b*F(j,32)
            x,y=shell(t,a,b)
            xx,yy=shell(-t,a,b)
            require(x==xx and y+yy==b-a and abs(x)<=min(y,yy), "shell symmetry")
    print("Shell quadratures checked on three radial pairs, including complete cancellation.")


def determinant(g00,g01,g11):
    return g00*g11-g01*g01


def check_records():
    rng=Random(31129)
    for trial in range(128):
        for sharp in (False,True):
            g00=g01=g11=tv=theta_ab=theta_ba=0
            samples=[]
            for _ in range(4):
                s=2*rng.randint(1,9)
                def cross():
                    return rng.choice((-s//2,s//2)) if sharp else rng.randint(-12,12)
                z=cross()
                w=0 if sharp else rng.randint(-17,17)
                samples.extend([(s,0,w,z), (0,s,z,w)])
            for sa,sb,x,y in samples:
                g00+=sa**2+4*x*x
                g11+=sb**2+4*y*y
                g01+=sa*sb+4*x*y
                theta_ab+=x*sb
                theta_ba+=y*sa
                tv+=2*abs(sa*y-sb*x)
            require(theta_ab==theta_ba and tv>=4*abs(theta_ab), "reciprocity")
            det=determinant(g00,g01,g11)
            require(det>=tv*tv, "record bound")
            if sharp:
                require(det==tv*tv and g01==0, "sharp gain choice")
    print("Record area inequality checked on 128 exact pairs of generic and sharp examples.")


def arctan_bounds(k, n=30):
    a=sum(F((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(n))
    return a, a+F(1,(2*n+1)*k**(2*n+1))


def pi_bounds():
    a,b=arctan_bounds(5)
    c,d=arctan_bounds(239)
    lo=F("3.141592653589793238462643383279")
    hi=lo+F(1,10**30)
    require(lo<16*a-4*d<16*b-4*c<hi, "Machin bounds")
    return lo,hi


def finite_bound():
    pl,pu=pi_bounds()
    require(2*pl>6 and F(1,5)<F(3,5)**2, "large-duration bound")
    # Polynomial identity and positivity on 1<=t<=2, checked at five
    # rational points. Both polynomials have degree at most four.
    for j in range(5):
        t=1+F(j,4)
        e=F(5,6)-F(2,3)/t**3
        n=F(3,8)*(F(2,3)*(t-1)+(1-(2-t)**2)/t)
        require(8*t**3*(F(3,5)*e-n)==t**2*(3-t)**2-F(16,5),
                "wavefront polynomial")
        require(t*(3-t)==2+(t-1)*(2-t), "concave lower bound")
        require(F(2,3)*t*t-2*(1-(2-t)**2)==F(2,3)*(2*t-3)**2,
                "cap upper bound")
    require(4-F(16,5)==F(4,5)>0,"strict wavefront margin")
    rt=F(isqrt(33*10**20),10**10)
    # R=1, D=40, tau=D. Radial ground state beats the static
    # upper bound. Avoid cancellation using a lower bound on sqrt.
    d=40
    r=F(isqrt((d*d-4)*10**30),10**15)
    require(1/(2*pu**2*d**2)>1/r-F(1,d),"radial vs static")
    d=6
    r=F(isqrt((d*d-4)*10**30),10**15)
    require(1/(2*pu**2*d**2)>1/r-F(1,d)-F(2,d**3),
            "radial vs static with fixed center of mass")
    # Integrate the exact distance density of two independent uniform
    # ball points. Its moments give the front overlap of axial translations.
    def moment(j):
        return sum(c*F(2**(k+j+1),k+j+1)
                   for k,c in ((2,3),(3,F(-9,4)),(5,F(3,16))))
    s=F(7,2)
    require(moment(0)==1, "unit distance mass")
    axial=(s*s*moment(-1)+2*s*moment(0)+moment(1))/(2*s**4)
    require(axial==F(6364,84035)>F(1,16)>2/rt-F(2,7),
            "translation beats the static bound")
    # Matched sinusoidal taper at v=1/2, plus explicit pulse ratio.
    require(2/pu+3*pl/4 > F("2.99"), "smooth-switch enhancement")
    a=F(8,5)
    ratio=16*a**6/315*(1+22*a*a/144+1104*a**4/(144*495))
    require(ratio>F(127,100),"electric pulse margin")
    print("Axial translation at D/R=3.5, sine taper and electric pulse checked.")
    print("All-hold bound at D/R >= 3 and radial reversals at D/R = 6, 40 checked.")


def exp_pos(x):
    """Rational enclosure by Taylor on [0,1] and repeated squaring."""
    z=x/128
    require(0<z<1, "exponential argument")
    p=sum(z**k/factorial(k) for k in range(25))
    unit=10**36
    return (F(int(p*unit),unit)**128,
            F(int((p+F(2,factorial(25)))*unit)+1,unit)**128)


def show(x):
    with localcontext() as c:
        c.prec=14
        return f"{D(x.numerator)/D(x.denominator):.9E}"


def finite_strength(r, d, m):
    """Three local rings and one comparison of flags, using rational radii."""
    table = {
        "2.1": (8, "1.10e-7", "3.59e-7", "7.07e-6", ".025", "6.64e-5"),
        "3": (12, "4.41e-18", "1.19e-17", "1.52e-13", "7.7e-5", "5.34e-10"),
        "5": (17, "2.61e-34", "6.16e-34", "1.03e-25", "6.76e-9", "3.48e-18"),
        "8": (24, "1.22e-56", "2.69e-56", "1.84e-42", "1.76e-14", "2.41e-29"),
        "12": (33, "1.15e-85", "2.45e-85", "3.13e-64", "9.79e-22", "8.73e-44"),
    }
    n, g33, g34, g44, x4, joint = table[r]

    def local(a, b, x, ratio, threshold):
        y = ratio**2*x
        ex, ey = x**(a-1)/factorial(a-1), y**(b-1)/factorial(b-1)
        require(0 < x+ex <= 1 and 0 < y+ey <= 1 and ratio > 0, "ring domain")
        lower = (d*(x+y)/2-(ex+ey)/2-144*m*m*(x+y)**2
                 -m*((x+y)/2-ratio*x*(1-x-ex)*(1-y-ey)))
        require(lower > F(threshold), f"local {a} x {b} margin at {r}")
        return lower

    require(0 < d < m, "moment bounds")
    ratio = m/(m-d)
    local_values = [local(3, 3, d, 1, g33), local(3, 4, d*(1+ratio), ratio, g34),
                    local(4, 4, F(x4), 1, g44)]
    w0=F(".60653")
    require(w0<sum(F(-1,2)**i/factorial(i) for i in range(12)), "vacuum weight")
    first=F(1,2)**(n-1)/factorial(n-1)
    second=F(1,2)**(n-2)/factorial(n-2)
    require(0<first<w0 and n>=5, "tail regime")
    gn=(w0-first)**2*d/2-first-m*(second+first)/2-12*m*m
    require(gn>F(joint), "common flag margin")
    return n, local_values, gn


def check_trials(r, dl, dh, gap):
    """Prove the two 5%-error trial rows without floating-point logarithms."""
    # The first number in each row is ruled out, even for joint tests.
    forbidden, sufficient = {
        "2.1": (7_447_598, 60_649_303),
        "3": (1879 * 10**14, 1526 * 10**15),
    }[r]
    zlo, zhi = ((d / (1-d))**2 for d in (dl, dh))
    require(0 < zlo < zhi < 1, "squared squeezing range")
    # z + z^2/2 <= -log(1-z) <= z + z^2/[2(1-z)].
    rate_lo = zlo + zlo**2 / 2
    rate_hi = zhi + zhi**2 / (2*(1-zhi))
    require(exp_pos(forbidden * rate_hi)[1] < F(100, 19), "trial lower bound")
    rate_test = 2 * gap**2 / 9
    require(exp_pos(sufficient * rate_test)[0] > 20, "trial upper bound")
    if r == "2.1":
        # Check both ceilings. The first is a ceiling for the necessary
        # condition only. It does not assert an achievable test at that count.
        require(exp_pos((forbidden+1)*rate_lo)[0] > F(100, 19), "necessary ceiling")
        require(exp_pos((sufficient-1)*rate_test)[1] < 20, "sufficient ceiling")
    print(f"  5% errors, N > {forbidden:,} necessary, {sufficient:,} sufficient.")


def root_bounds(a):
    """Enclose sqrt(a) on a rational grid by integer square root."""
    scale = 10**15
    k = isqrt(a.numerator * scale**2 // a.denominator)
    return F(k, scale), F(k+1, scale)


def check_eight(d, m):
    """Rational bounds on the zero-plus-seven decoder with no flag exchange."""
    x = F(1, 2)
    require(7*F(3, 28)+F(1, 4) == 1 and 7*F(3, 28)*x == F(3, 8), "budget")
    # Alternating exponential bounds, Q = (3/4) exp(-x).
    qlo = F(3, 4) * sum((-x)**k/factorial(k) for k in range(16))
    qhi = qlo + F(3, 4) * x**16/factorial(16)
    plo, phi = F(1, 4)+qlo, F(1, 4)+qhi

    def tail(k):
        return qhi * x**k / (factorial(k) * (1-x/(k+1)))

    u = 7*qhi*x**6 / (factorial(6) * (1-8*x/49))
    c_lo = root_bounds(plo*qlo*x)[0] + root_bounds(x**3*qlo**2/(4*phi))[0]
    c_hi = root_bounds(phi*qhi*x)[1] + root_bounds(x**3*qhi**2/(4*plo))[1]
    err = root_bounds(u * tail(7))[1]
    e, t, c = F("0.0000107"), F("0.2679"), F("0.4961")
    require(tail(6) < e, "eight vacuum tail")
    require(qhi*x+x**2*qhi/(4*plo)+u < t, "eight one-photon tail")
    require(c < c_lo-err and c_hi+err < F(1, 2), "eight coherence interval")

    # 2^j (2j-1)!! / j! from normally ordered total-number moments.
    def coefficient(j):
        return F(factorial(2*j), factorial(j)**2)

    require((coefficient(1), coefficient(3), coefficient(5)) == (2, 20, 252),
            "Wick tails")
    cost = (F(3, 2) + root_bounds(F(40))[1] + root_bounds(F(80))[1]/4
            + root_bounds(252*m)[1])
    require(cost < 11 and c**2 < t, "eight quadratic cost and monotonicity")
    lower = c**2*m - t*(m-d) - e - 11*m**2
    require(lower > F("7.11e-5"), "eight deterministic margin")
    print(f"  Eight local branches, S=3/8, conservative excess {show(lower)}.")


def check_readout():
    # Test the candidate brackets of J. Vorel, Causal-Diamonds, Appendix E
    # independently from the stated kernel, then bound the detector signals.
    from crossing import verify_bracket
    rows=[
        ("2.1","2.4376400774","4.7146e-4","1.250e-3","0.99794"),
        ("3","6.2496154923","2.9728e-9","1.218e-8","0.99999997"),
        ("5","12.1963620598","2.2886e-17","1.571e-16","0.999999999999999"),
        ("8","20.3800299175","1.5630e-28","1.714e-27","0.999999999999999"),
        ("12","31.0171379107","4.7967e-43","7.884e-42","0.999999999999999")]
    pl,pu=pi_bounds()
    print("Bounds below are shown rounded. Strict comparisons use the fractions in check.py.")
    print("Diamond ratio   delta (lower)   M (upper)      Bell excess (lower)")
    for r,l,d0,m0,f0 in rows:
        l=F(l)
        h=l+F(1,10**10)
        size=verify_bracket(F(r),l,h)
        print(f"  Spectral crossing bracket for xi={r} verified with {size} rows and tail.")
        dl=1/(1+exp_pos(pu*h)[1])
        dh=1/(1+exp_pos(pl*l)[0])
        # Conservatively round deficit bounds outward to 65 decimals.
        unit=10**65
        dl,dh=F(int(dl*unit),unit), F(int(dh*unit)+1,unit)
        slope=2*l*sum(1/(h*h+j*j) for j in (1,3,5))
        m=pu*dh*(1-dl)/slope
        gap=dl/(1-dl)**2/(1+2*m-dl)-F(15,2)*m**3
        require(m<F(m0) and gap>F(d0), "diamond table")
        # gap(d)/d increases with d for a fixed upper bound m.
        require(gap*(1-2*dh)>F(f0)*dl, "efficiency")
        print(f"{r:>7}     {show(dl)}  {show(m)}  {show(gap)}")
        require(dl>F(d0), "alternate lower bound on delta")
        n, local_values, gn = finite_strength(r, F(d0), F(m0))
        print("  Local 3x3, 3x4, 4x4", *(show(value) for value in local_values),
              f"common flag N={n} {show(gn)}")
        if r in ("2.1", "3"):
            check_trials(r, dl, dh, F(d0))
        if r == "2.1":
            check_eight(F(d0), F(m0))


def main():
    from readout import main as fock_check
    check_limit()
    finite_bound()
    check_shells()
    check_records()
    check_readout()
    fock_check()


if __name__=="__main__":
    main()
