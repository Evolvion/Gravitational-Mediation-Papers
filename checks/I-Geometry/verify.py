#!/usr/bin/env python3
"""Reproduce the two separation intervals, tabulated overlaps and Figure 1.

All certified decisions use integers/Fractions.  Plotting uses decimal display
coordinates only, after the corresponding ordinates have been certified.
No external dependencies.  Run with --write-plot only to regenerate plot.tex.
"""
import argparse
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path

Q = 10**40
TERMS = 192
ROOTS = {
    1: ("2.035824329861", "2.035824329862", 212),
    2: ("2.025418034295", "2.025418034296", 251),
}
# Gap in thousandths of a radius. The two norms are rounded at 1e-8.
SAMPLES = (
    (5, 89102830, 87534666),
    (7, 87031120, 85064607),
    (10, 84427668, 81938432),
    (12, 82914604, 80112736),
    (15, 80878178, 77647790),
    (17, 79641377, 76147384),
    (20, 77928406, 74066343),
    (22, 76865445, 72773781),
    (25, 75369672, 70954071),
    (27, 74429504, 69810123),
    (30, 73093025, 68184211),
    (32, 72245755, 67153836),
    (35, 71032784, 65679582),
    (36, 70642625, 65205653),
    (37, 70259076, 64739905),
    (40, 69145615, 63388800),
    (42, 68432083, 62523857),
    (45, 67401081, 61275484),
    (47, 66737992, 60473574),
    (50, 65776801, 59312676),
    (52, 65156804, 58564902),
    (55, 64255727, 57479701),
    (57, 63673106, 56779095),
    (60, 62824506, 55760255),
    (100, 53642584, 44896051),
    (500, 20888254, None),
    (1500, 5751073, None),
    (3000, 1760386, None),
)


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def grid(x):
    """Encode an exactly representable rational in fixed-point."""
    m = x * Q
    require(m.denominator == 1, "off grid")
    return int(m)


def sums(u, lam, upward):
    """Positive series T_0,T_1,T_2, rounded uniformly in one direction.

    All input arguments except upward have implicit denominator Q.
    For a lower bound take the lower u and upper lam, conversely for upper.
    """
    def div(x, y):
        require(x >= 0 and y > 0, "positive-series domain")
        return (x + (y-1 if upward else 0)) // y

    q = div(u*u, Q)
    w, s = q, [0, 0, 0]
    for n in range(1, TERMS+1):
        t = div(w*Q, lam-div(u*w, Q))
        s[0] += t
        s[1] += n*t
        s[2] += n*n*t
        w = div(w*q, Q)
    result = [F(a, Q) for a in s]
    if upward:
        # w >= u^(2m), m = TERMS+1.  Later denominators only increase.
        m = TERMS+1
        for j in range(3):
            ratio = F(q, Q)*F(m+1, m)**j
            require(ratio < 1, "geometric tail does not contract")
            result[j] += F(m**j*w, lam-div(u*w, Q))/(1-ratio)
    return result


def secular(p, s, lam=None):
    """Return rigorous lower and upper bounds on F_p(s,lam)-1."""
    k = grid(s)
    require(k > 2*Q and p in ROOTS, "unsupported geometry")
    disc = isqrt(k*k-4*Q*Q)
    ul, uh = (k-disc-1)//2, (k-disc+1)//2
    if lam is None:
        ll = isqrt(Q*Q//2)
        lh = ll+1
    else:
        ll = lh = grid(lam)
    require(uh**3 < ll*Q*Q and lh < ul, "trial outside the first spectral gap")
    lo, hi = sums(ul, lh, False), sums(uh, ll, True)
    a, b = lo[0], hi[0]
    if p == 2:
        a -= hi[1]**2 / lo[2]
        b -= lo[1]**2 / hi[2]
    require(0 < a <= b, "invalid least-squares bounds")
    return F(ul-lh, Q)*a-1, F(uh-ll, Q)*b-1


def direct(p, left, right, N):
    """Independent Rayleigh and Schur tests on the original Pascal matrix.

    No spectral transformation, root approximation, or finite-section
    convergence assumption enters these two inequalities.
    """
    scale, eps = 10**26, 10**11
    a, b = right.numerator, right.denominator
    ap = [a**i for i in range(2*N+3)]
    bp = [b**i for i in range(2*N+3)]
    indices = range(p, N+1)
    # M-1 <= scale*K(right) <= M, including the first omitted row.
    M = [[1+scale*comb(i+j, i)*bp[i+j+1]//ap[i+j+1] for j in indices]
         for i in range(p, N+2)]

    def mv(x):
        return [sum(a*b for a, b in zip(row, x)) for row in M]

    # Merely obtain a witness. Final tests do not assume convergence.
    x = [scale]*len(indices)
    for _ in range(78):
        y = mv(x)[:-1]
        pivot = max(y)
        x = [scale*v//pivot for v in y]
    y = mv(x)
    # At right, test x+eps (x_j=0 for j>N). The constant part has known
    # full row sum. Beyond N all retained columns decrease in row index.
    upper = max(F(c+eps*(1+scale*bp[i+1]//(a-b)**(i+1)), scale*(v+eps))
                for i, v, c in zip(range(p, N+2), x+[0], y))
    # At left, (right/left)^(i+j+1) >= 1 + (i+j+1)*(right/left-1).
    # Symmetry turns i+j+1 into 2i+1 under the quadratic form.
    sx = sum(x)
    lower = sum(v*(c-sx)*(1+(2*i+1)*(right/left-1))
                for i, v, c in zip(indices, x, y))
    lower /= scale*sum(v*v for v in x)
    return lower, upper


def certify(skip_direct=False):
    for p, (left, right, N) in ROOTS.items():
        l, r = F(left), F(right)
        a, b = secular(p, l)[0], secular(p, r)[1]
        require(a > 0 > b, "threshold not bracketed")
        print(f"{left} < s_{p} < {right}  [secular signs +, -]")
        if not skip_direct:
            lower, upper = direct(p, l, r, N)
            require(2*upper**2 < 1, "weighted row test failed")
            require(lower > 0 and 2*lower**2 > 1, "Rayleigh test failed")
            print(f"  Pascal tests at N={N}. Scaled integer margins "
                  f"{int((2*lower**2-1)*10**15)}, "
                  f"{int((1-2*upper**2)*10**15)} in units 1e-15.")
    count = 0
    for gap, *values in SAMPLES:
        s = 2+F(gap, 1000)
        for p, v in enumerate(values, 1):
            if v is None:
                continue
            low, high = F(2*v-1, 2*10**8), F(2*v+1, 2*10**8)
            require(secular(p, s, low)[0] > 0 and secular(p, s, high)[1] < 0,
                    f"failed norm rounding at {s}, p={p}")
            count += 1
    # Outside the first spectral gap for p=2, use the direct tests.
    for ss, v in (("2.5", 11245558), ("3.5", 1479582), ("5", 216045)):
        low, high = F(2*v-1, 2*10**8), F(2*v+1, 2*10**8)
        lower, upper = direct(2, F(ss), F(ss), 80)
        require(low < lower <= upper < high, "failed direct norm rounding")
        count += 1
    print(f"Certified {count} rounded overlap values.")
    # Finite disks, in units of their radius. Use pi < 22/7.
    R, D, t, d = F(100), F("200.02"), F("0.01"), F(1, 8)
    require(9+((D-d+t)/2)**2 < R**2 and D > 2*R, "disk containment")
    bound = 1-2*d/(F(16*7, 3*22)-F(1, 2)-2*t/3)
    require(bound > F(789, 1000), "finite disk witness")
    print("Finite disks fit in disjoint balls, overlap > 0.789.")


def plot():
    """Plain LaTeX picture. Coordinates are used only for display."""
    out = [r"% Regenerated by verify.py --write-plot. All nodes certified.",
           r"\setlength{\unitlength}{1mm}\begin{picture}(146,65)\footnotesize"]

    def y(v):
        return 10+140*(v-.55)

    def x(g):
        return 14+2.10*(g-5)

    def label(a, b, text, alignment=""):
        out.append(rf"\put({a:.3f},{b:.3f}){{\makebox(0,0)[{alignment}]{{{text}}}}}")

    def line(x1, y1, x2, y2):
        if x1 == x2:
            out.append(rf"\put({x1:.3f},{y1:.3f}){{\line(0,1){{{y2-y1:.3f}}}}}")
        elif y1 == y2:
            out.append(rf"\put({x1:.3f},{y1:.3f}){{\line(1,0){{{x2-x1:.3f}}}}}")
        else:
            out.append(rf"\qbezier({x1:.3f},{y1:.3f})({(x1+x2)/2:.3f},"
                       rf"{(y1+y2)/2:.3f})({x2:.3f},{y2:.3f})")

    out.append(r"\color{seriesMuted!24}\linethickness{0.25pt}")
    for v in [.55, .60, .65, .70, .75, .80, .85, .90]:
        line(x(5), y(v), x(60), y(v))
        label(12, y(v), r"\color{seriesInk}$"+f"{v:.2f}$", "r")
    for g in range(10, 61, 10):
        line(x(g), y(.55), x(g), y(.9))
        label(x(g), 7.3, r"\color{seriesInk}$"+rf"{g/10:.0f}\%$")
    out.append(r"\color{seriesInk}\linethickness{0.4pt}")
    label(x(5), 7.3, r"$0.5\%$")
    label(72, 2.4, r"Gap as a fraction of the radius, $(D-2R)/R$")
    line(x(5), y(.55), x(5), y(.90))
    line(x(5), y(.55), x(60), y(.55))
    threshold = 2**-.5
    line(x(5), y(threshold), x(60), y(threshold))
    label(x(60)+1, y(threshold), r"$1/\sqrt{2}$", "l")
    label(x(5), 63.1, r"Maximum energy overlap", "l")
    for p, color, key in [(1, "seriesSea", r"Equal mass"),
                          (2, "seriesWarm", r"Equal mass and centre of mass")]:
        out.append(rf"\color{{{color}}}\linethickness{{0.85pt}}")
        previous = None
        for row in SAMPLES:
            if row[0] > 60:
                break
            point = (x(row[0]), y(row[p]*1e-8))
            if previous:
                line(*previous, *point)
            previous = point
        root = x((float(ROOTS[p][0])-2)*1000)
        label(root, y(threshold), r"\large$\bullet$")
        out.append(r"\linethickness{0.35pt}")
        for i in range(8):
            line(root, y(.55)+i*2.7, root, y(.55)+i*2.7+1.25)
        xx = x(33)
        yy = y(.874 if p == 1 else .837)
        out.append(r"\linethickness{0.85pt}")
        line(xx, yy, xx+6, yy)
        label(xx+8, yy, rf"$\kappa_{p}$ \enspace {key}", "l")
    out.append(r"\end{picture}")
    return "\n".join(out)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fast", action="store_true", help="omit direct threshold checks")
    parser.add_argument("--write-plot", action="store_true", help="regenerate plot.tex")
    args = parser.parse_args()
    certify(args.fast)
    path = (Path(__file__).resolve().parents[2] / "paper/I-Geometry/plot.tex")
    data = plot()
    if args.write_plot:
        path.write_text(data, encoding="utf-8")
    require(path.read_text(encoding="utf-8") == data, "stale plot.tex")
    print("Figure source verified.")


if __name__ == "__main__":
    main()
