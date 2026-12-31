"""Proof checks for Paper II. Only integer and rational operations are trusted.

All divisions in the numerical part are interval divisions. The only functions
evaluated from series are sin, cos, and exp(-x) on [0,7/5]. Odd and even partial
sums bracket these by the alternating-series test. Decimal display is outward.
"""
from fractions import Fraction as F
from math import isqrt, factorial
from dataclasses import dataclass

SCALE = 10**48


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def lower(t, unit=SCALE):
    return F((unit*t)//1, unit)


def upper(t, unit=SCALE):
    return -lower(-t, unit)


@dataclass(frozen=True)
class I:
    lo: F
    hi: F

    def __init__(self, lo, hi=None):
        lo, hi = F(lo), F(hi if hi is not None else lo)
        require(lo <= hi, "reversed endpoints")
        object.__setattr__(self, "lo", lower(lo))
        object.__setattr__(self, "hi", upper(hi))

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, other):
        y = num(other)
        return I(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-num(other))

    def __rsub__(self, other):
        return -self + num(other)

    def __mul__(self, other):
        y = num(other)
        ends = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return I(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = num(other)
        require(y.lo > 0, "positive denominator")
        return self * I(1/y.hi, 1/y.lo)

    def __rtruediv__(self, other):
        return num(other) / self

    def square(self):
        return self * self

    def root(self):
        require(self.lo >= 0, "nonnegative radicand")
        lf = isqrt((self.lo * SCALE**2)//1)
        uf = isqrt((self.hi * SCALE**2)//1) + 1
        return I(F(lf, SCALE), F(uf, SCALE))

    def fit(self, left, right, label):
        require(F(left) < self.lo <= self.hi < F(right), label)

    def show(self, n=17):
        def digits(v):
            a = int(v * 10**n)
            require(a >= 0, "display expects nonnegative intervals")
            return str(a//10**n) + "." + str(a%10**n).zfill(n)
        return f"[{digits(lower(self.lo, 10**n))}, {digits(upper(self.hi, 10**n))}]"


def num(t):
    return t if isinstance(t, I) else I(t)


def series(x, step, start):
    """Terms (-1)^i x^(step*i+start)/(step*i+start)! from i=0."""
    require(0 <= x.lo and x.hi <= F(7,5), "series domain")
    # x is a small interval. Integer powers here are exact rational endpoints.
    out = I(0)
    for i in range(44):
        j = i*step+start
        term = I(x.lo**j/factorial(j), x.hi**j/factorial(j))
        if i == 43:
            return I((out-term).lo, out.hi)
        out += (-1)**i * term
    raise RuntimeError


def values(c):
    x = series(c, 1, 0)
    sn = series(c, 2, 1)
    cs = series(c, 2, 0)
    a = x.square()
    r = (1-a.square())/2
    s = 1-r
    u = 2*x*sn/r
    v2 = 8/(1+a).square()
    U = (1+u.square()).root()
    V = (1+u.square()+v2).root()
    L = cs/sn-1-2*a.square()/r
    J = U*(cs/sn-1)+L
    K = L-(2*a/(1+a))*U*v2/((1+U)*(v2+U+V))
    raw = r*(U-1)/4
    heralded = (U-1)/(2*(1+V))
    p = x*cs
    factor = 1/(1-p.square()).root()
    t_plus = r*(1+U)/2
    t_minus = r*(U-1)/2
    require(s.lo > t_minus.hi and t_plus.lo > t_minus.hi, "CHSH axes")
    bell = 2*(s.square()+t_plus.square()).root()
    bias = p*r*factor.square()
    tx = (s-p.square())*factor.square()
    major, minor = t_plus*factor, t_minus*factor
    # Probability of the normalizing filters when each is scaled to norm one.
    ok = (r*V+r)/2 * ((1+s-2*p)/(1+s+2*p)).root()
    return dict(J=J, K=K, raw=raw, heralded=heralded, bias=bias,
                middle=tx, major=major, minor=minor, chsh=bell, success=ok)


def peak(decimal, derivative, column, bounds):
    unit = len(decimal.partition(".")[2])
    c = I(decimal, F(decimal) + F(1, 10**unit))
    require(values(I(c.lo))[derivative].lo > 0, "left slope")
    require(values(I(c.hi))[derivative].hi < 0, "right slope")
    out = values(c)
    out[column].fit(*bounds, "maximum enclosure")
    print(column, "c in", c.show(unit), "N in", out[column].show())
    return out


def steering(data):
    data["bias"].fit(".187", ".188", "bias")
    data["major"].fit(".679", ".680", "largest singular value")
    data["middle"].fit(".460", ".461", "middle singular value")
    data["minor"].fit(".173", ".174", "smallest singular value")
    # Conditional mean of ||T^t n||^2 in equal-area bands of |n_minor|.
    n = 8
    mean = I(0)
    transverse = (I(".680").square()+I(".461").square())/2
    for i in range(n):
        q = F((i+1)**3-i**3, 3*n*n)
        mean += (I(".174").square()*q + transverse*(1-q)).root()/n
    require(mean.hi < F(".475"), "Jensen band bound")
    k = I(".22")
    require((1-2*mean-k.square()).lo > 0, "available band")
    lower_band = k*(1-k.square()).root()*(I(".679")+I(".173"))/2
    require(lower_band.lo > F(".475")*F(".188"), "bias realizable")
    print("upper bound on m", mean.show(10),
          "band coefficient lower bound", lower_band.show(10))


def optimization():
    """Bounds for the arithmetic-mean balancing step of the filtered proof."""
    for w in [I("1"), I("1.2"), I("1.4")]:
        x = series(w, 1, 0)
        sn, cs = series(w, 2, 1), series(w, 2, 0)
        sh, ch = (1/x-x)/2, (1/x+x)/2
        sh2, ch2 = 2*sh*ch, sh.square()+ch.square()
        Fwt = (x*sh2/sn).square()
        G = 1+2*(sh/sn).square()
        if w.lo == 1:
            require(Fwt.hi < F("2.52"), "first weighted F bound")
            require(((2*ch2/sh2-cs/sn)/w).hi < F("1.45"), "F log slope")
        if w.lo == F(7,5):
            require(Fwt.hi < F("4.5"), "second weighted F bound")
            require(((1-1/G)*(ch/sh-cs/sn)/w).hi < F(".61"), "G log slope")
        if w.lo == F(6,5):
            require((1+2*sh.square()).lo > F(11,2), "large z lower bound for l")
            require((2*(1+(x*sh2).square()).root()-2).lo > F("1.8"), "large z for j")
    for j,l in [(I("1.5"), I("1.5")), (I(".9"), I("2.75"))]:
        f = ((j+2).root()-j.root())/(2*((j+4*l).root()+j.root()))
        require(f.hi < F(".09"), "tail exclusion")
    print("verified arithmetic-mean optimization and tail constants")


def asymmetric_bell():
    """Uniform lower bound for two paths against three, all runs counted."""
    p, q = F(1, 6), F(5, 6)
    u = F(22, 7)*F(1000, 999)
    def lower(z):
        return 1-z+z*z/2-z**3/6
    a = q*(1-lower(u/80))/2
    atten = lower(u*(F(1, 25)+F(1, 320)))
    inv = F(7071, 10000)
    require(a>0 and atten>0 and 2*inv**2<1 and 2*p*q>p*p+a, "Bell signs")
    score = 2*(q*q-a+inv*(2*p*q-p*p-a+2*p*q*atten))
    require(score>F("2.03057"), "two by three raw Bell signal")
    # At s=2+1e-7 the m=1 angular block alone provides k>=.999
    # because exp(-3 acosh(s/2)) >= 1-3 sqrt(s-2).
    require(9*F("1e-7")<F(".001")**2, "positive-gap realization")
    print("Two by three raw CHSH > 2.03057 for j>=40C and Cj(1-k)<=1/25.")


def main():
    asymmetric_bell()
    optimization()
    raw = peak(".7474624279878782229879", "J", "raw",
               (".08128964807015220", ".08128964807015221"))
    post = peak(".5292143672068599804010", "K", "heralded",
                (".09239880417361704", ".09239880417361705"))
    raw["chsh"].fit("1.65178593", "1.65178594", "peak CHSH")
    double = 2*raw["raw"]*(1+raw["raw"])
    double.fit(".17579530", ".17579532", "two-copy negativity")
    print("CHSH at raw peak", raw["chsh"].show(12))
    print("two-copy negativity", double.show(12))
    print("success at filtered peak", post["success"].show(12))
    post["success"].fit(".37257", ".37258", "filter probability")
    p = I(".5") + raw["raw"]
    three_success = p*p*p + (1-p)*(1-p)*(1-p)
    three_chsh = 2*I(2).root()*p*p*p / three_success
    three_chsh.fit("2.05893","2.05894","three-copy CHSH violation")
    three_success.fit(".26982",".26983","three-copy success")
    print("three-copy success", three_success.show(12))
    print("three-copy CHSH", three_chsh.show(12))
    steering(raw)


if __name__ == "__main__":
    main()
