"""Independent finite-section verification of the crossing kernel in Paper III.

Only the displayed integral kernel is used. The field-to-kernel reduction is
a separate premise. Python's integers give outward rounding in all decisions.
"""
from fractions import Fraction


_SCALE = 10**38
_TAIL = Fraction(1, 10**15)


def ceil_div(a, b):
    return -(-a//b)


def coefficients(xi, value, count, upper):
    """Directed rounding for the first count coefficients and the next one."""
    a = (value**2+1)*(value**2+9)*(value**2+25)/(120*xi**6)
    up = ceil_div if upper else int.__floordiv__
    values = [up(a.numerator*_SCALE, a.denominator)]
    for n in range(count):
        growth = (4+(value**2+25)/((n+1)*(n+6)))/xi**2
        values.append(up(growth.numerator*values[-1], growth.denominator))
    return values, growth


def dot(rows, coeff, v):
    """Multiply by the nonsymmetric matrix 1/(6+i+j) times a_j."""
    w = [a*t for a, t in zip(coeff, v)]
    return [sum(c*t for c,t in zip(row,w)) for row in rows]


def verify_bracket(xi, lo, hi):
    if not (xi>2 and 0<lo<hi):
        raise ArithmeticError("crossing domain")
    # Choose the dimension independently by an upper bound on the trace
    # tail, using the decreasing ratio of successive coefficients.
    size = 8
    while True:
        upper, growth = coefficients(xi, lo, size, True)
        if growth<1 and upper[-1] < _SCALE*(2*size+6)*(1-growth)*_TAIL:
            break
        size += max(4, size//5)
        if size>2000:
            raise ArithmeticError("insufficient tail bound")
    lower, _ = coefficients(xi, hi, size, False)
    weights = [_SCALE//(i+6) for i in range(2*size-1)]
    below = [weights[i:i+size] for i in range(size)]
    above = [[w+1 for w in row] for row in below]
    # The iteration supplies a trial vector and has no proof role.
    v = [_SCALE]*size
    for _ in range(36):
        y = dot(below, lower, v)
        v = [_SCALE*t//y[0] for t in y]
    low_side = dot(above, upper, v)
    high_side = dot(below, lower, v)
    for i, t in enumerate(v):
        target = _SCALE**2*t
        if not (t>0 and low_side[i] < (1-_TAIL)*target < target < high_side[i]):
            raise ArithmeticError(("spectral interval", xi, i))
    return size
