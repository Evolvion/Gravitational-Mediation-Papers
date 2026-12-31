"""Additional interval checks for the steering results in Paper II.

Run python3 -B povm.py with balanced.py and certify.py alongside.
All decisions use integers and Fractions.
"""
from fractions import Fraction as F

from balanced import S, certificate, sphere_bound
from certify import I, peak, require, series


def neighborhood():
    raw = peak(".7474624279878782229879", "J", "raw",
               (".08128964807015220", ".08128964807015221"))
    raw["bias"].fit(".187", ".188", "bias")
    raw["major"].fit(".679", ".680", "major")
    raw["middle"].fit(".460", ".461", "middle")
    raw["minor"].fit(".173", ".174", "minor")
    # The canonical bias may have any additional component of norm <= .004.
    # A stretch of 1.09 costs at most 1.09 * .004 / 2 in dual support.
    upper = [S*i//1000 for i in (190, 462, 681, 175)]
    mu = S*109//100
    ok, cells, depth = certificate(upper, mu, slack=4*mu//1000)
    require(ok, "peak neighborhood")
    print("Peak neighborhood verified on", cells, "cells at depth", depth)


def normal_forms():
    x = series(I("1.09"), 1, 0).square()
    sh = (1/x-x)/2
    ch = (1/x+x)/2
    require((sh/I("2.18")).lo > 2 and ch.hi < F("4.5"),
            "imbalance cutoff")
    require((sh/I("2.18")-(ch-1)/2).lo > F(".25") > x.hi,
            "concave comparison")
    require(((1+I(2).root())/3).hi < F(".805"), "largest singular value")
    m = sphere_bound(*(S*i//1000 for i in (805, 380, 185)))
    require(m < 499*S//1000, "normal-form spherical mean")
    print("Normal-form majorant spherical mean <=", F(m, S))


if __name__ == "__main__":
    neighborhood()
    normal_forms()
