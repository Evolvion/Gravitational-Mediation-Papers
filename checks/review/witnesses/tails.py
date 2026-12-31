"""Independent rational checks of analytic steering tails and binary peak."""
from fractions import Fraction as F
from bounds import num, hull, curve, expneg, elementary, pi, S


def peak():
    c = hull(num(".74746242798787822298"),num(".74746242798787822300"))
    assert curve(num(".74746242798787822298"), False)[1].lo > 0
    assert curve(num(".74746242798787822300"), False)[1].hi < 0
    x = expneg(c)
    p = x*elementary(c,"cos")
    r = (1-x**4)/2
    R = (r*r+4*(x*elementary(c,"sin"))**2).sqrt()
    h = 1/(1-p*p).sqrt()
    (p*r*h*h).fits(".187",".188")
    (1-r*h*h).fits(".460",".461")
    (h*(R+r)/2).fits(".679",".680")
    (h*(R-r)/2).fits(".173",".174")
    total = num(0)
    for j in range(8):
        v = num(F((j+1)**3-j**3,3*8**2))
        total += (num(".174")**2*v
                  +(num(".680")**2+num(".461")**2)*(1-v)/2).sqrt()/8
    total.fits(0,".475")
    s = num(".22")
    assert (1-2*total-s*s).lo > 0
    guard = s*(1-s*s).sqrt()*(num(".679")+num(".173"))/2-total*num(".188")
    assert guard.lo > 0
    print("binary Jensen bound",total,"belt slack",guard)


def tiny_phase():
    c = num(".001")
    # 1-p² = 1-exp(-2c) + exp(-2c) sin²c. Take the worst
    # coefficient of c² over the whole interval [0,.001].
    assert (-2+(1-2*c)*(1-c*c/6)**2+num("1.01")).lo > 0
    assert (-1+4*c/3+num(".996")).hi < 0
    assert (-4+16*c/3+num("3.98")).hi < 0
    assert (1-c/2-num(".998")).lo > 0
    # Divide the numerator difference by c before enclosing to avoid
    # loss of precision at c=0. The coefficient of c is negative.
    A,B,C,D = map(num,("2.47","1.01",".998","3.98"))
    assert (C*2+D-A*2-B+(A*B-C*D)*c).lo > 0
    assert (2*A-1-num("3.9")+(num("3.9")-A*A)*c).lo > 0
    ((4-num(".996"))/(2-num(".996")*c)).fits(0,"1.51")
    ((num(2).sqrt()+1)/(2-B*c).sqrt()).fits(0,"1.71")
    ((num(2).sqrt()-1+2*c)/(2-B*c).sqrt()).fits(0,".30")
    mean2 = sum(num(t)**2 for t in ("1.51","1.71",".30"))/3
    assert (mean2-num("1.34")**2).hi < 0
    assert (2*(1-num(".99")**2)/3-4*mean2*c).lo > 0
    assert (num("1.97")**2-num("3.9")).hi < 0
    guard = num(".99")*(num("1.97")-num("1.71"))**2/(2*num("1.97"))-num(".01")*num("1.34")
    assert guard.lo > 0
    print("short-phase last pair guard",guard)


def late_phase():
    x = expneg("1.25")
    (x*x).fits(0,".083")
    (x*(pi()/2-num("1.25"))).fits(0,".1")
    expneg(1+pi()/2).fits(0,".1")
    ((1+x**4)/2).fits(0,".504")
    bound = 2*((num(".504")**2+(num(".25")+2*num(".083"))/num(".99"))/3).sqrt()+num(".05")/num(".99")
    assert bound.hi < S
    print("long-phase upper ratio",bound)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    peak()
    tiny_phase()
    late_phase()
