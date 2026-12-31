#!/usr/bin/env python3
"""Exact certificate for a one-copy Poissonian jump example in Part II.

The checks use Python integers and Fractions. The success test acts on
the unconditional matter state. The code never conditions on a jump.
"""
from fractions import Fraction as Q
from math import factorial, isqrt


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def root(n):
    unit=10**24
    floor=isqrt(n*unit**2)
    return Q(floor,unit), Q(floor+(floor**2!=n*unit**2),unit)


def exp_minus(x):
    """For x in [0,1] enclose exp(-x) by its degree 15 and 14 series."""
    check(0 <= x <= 1, "Taylor range")
    upper=sum((-x)**k/factorial(k) for k in range(15))
    return upper-x**15/factorial(15),upper


arms=((1,50),(0,51))
cells=tuple(tuple(a+b for a,b in zip(u,v)) for u in arms for v in arms)


def pair(i,j):
    """Two combined mass intensities on cells 1 and 2 in the reference limit."""
    # Re C_ij at zero phase and zero smearing is
    # (sum_r sqrt(c_ir c_jr) - 102)/6.
    bounds=[root(a*b) for a,b in zip(cells[i],cells[j])]
    u,v=[(102-sum(t[k] for t in bounds))/6 for k in (1,0)]
    return exp_minus(v)[0],exp_minus(u)[1]


def separation():
    """Bound the maximal loss coefficient in the two normal mixtures."""
    worst=0
    for i,ci in enumerate(cells):
        for j,cj in enumerate(cells):
            loss=sum(root(a*b)[1]*abs(Q(arms[i//2][l],a)-Q(arms[j//2][l],b))
                     for l,(a,b) in enumerate(zip(ci,cj)) if a*b)
            worst=max(worst,loss)
    check(worst==2,"normal mixture deficit")


def kron(a,b):
    return [[x*y for x in ra for y in rb] for ra in a for rb in b]


def coefficients(obs):
    """Coefficients of 1,x,y,z,r-1 from the explicit unscaled Kraus map."""
    f=[[12,-9],[0,4]]
    g=kron(f,f)
    out=[0]*5
    for i,ai in enumerate((0,1,1,2)):
        for j,aj in enumerate((0,1,1,2)):
            kind=0 if ai==aj else ai+aj
            term=sum(g[u][i]*obs[u][v]*g[v][j]
                     for u in range(4) for v in range(4))
            out[kind]+=term
            if ai==aj and i!=j:
                out[4]+=term
    return tuple(out)


def weighted(c,variables):
    return tuple(sum(a*x[k if a>=0 else 1-k] for a,x in zip(c,variables))
                 for k in (0,1))


def test_tangent():
    """2K' for the single jump k=(7,5,5,1), in Gaussian integer pairs."""
    # A=-X-2Y-2iZ. Represent a complex number by (real,imag).
    mul=lambda z,w:(z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
    dot=lambda z,w:z[0]*w[0]+z[1]*w[1]
    add=lambda *v:tuple(sum(x) for x in zip(*v))
    scale=lambda a,z:(a*z[0],a*z[1])
    A=[[(0,-2),(-1,2)],[(-1,-2),(0,2)]]
    F=[[(5,0),(5,0)],[(3,-4),(5,0)]]
    for i in range(2):
        for j in range(2):
            check(add(*(mul(A[i][k],F[k][j]) for k in range(2)))==
                  scale(1-2*j,F[i][j]), "F Z F^-1")
    def entry(i,j):
        a,b=divmod(i,2)
        c,d=divmod(j,2)
        return add((9*(i==j),0),scale(3*(a==c),A[b][d]),
                   scale(3*(b==d),A[a][c]),scale(-1,mul(A[a][c],A[b][d])))
    r=[[13,0,0,11],[0,5,3,0],[0,3,5,0],[11,0,0,13]]
    raw=sum((r[i][j]-18*(i==j))*r[u][v]*dot(entry(j,u),entry(i,v))
            for i in range(4) for j in range(4)
            for u in range(4) for v in range(4))
    check(Q(raw,18*4*36)==Q(128,81), "outward cone derivative")


def main():
    test_tangent()
    separation()
    I=[[1,0],[0,1]]
    V=[[-1,3],[3,1]]         # sqrt(10) U = 3X-Z
    iY=[[0,1],[-1,0]]
    d=coefficients(kron(I,I))
    j=coefficients(kron(V,V))
    k=tuple(-z for z in coefficients(kron(iY,iY)))
    check(d==(81409,-62208,23328,-41904,23328),"trace coefficients")
    check(j==(307633,-145152,127008,-283248,127008),"UU coefficients")
    check(k==(4608,0,-4608,0,4608),"YY coefficients")
    scale=4*16**4
    check((12**2+9**2+4**2)<16**2, "contractive filter")
    v=[(Q(1),Q(1)),pair(0,1),pair(0,3),pair(1,3),(Q(0),Q(0))]
    dl,dh=weighted(d,v)
    jl,jh=weighted(j,v)
    kl,kh=weighted(k,v)
    a,b=root(13)
    check(0<dl<=dh and jl>0 and kl>0, "positive trace and correlations")
    pl,ph=dl/scale,dh/scale
    sl=(3*jl+20*kl)/(5*b*dh)
    sh=(3*jh+20*kh)/(5*a*dl)
    check(Q(".00488902072")<pl<=ph<Q(".00488902073"),"success")
    check(Q("2.10121858552")<sl<=sh<Q("2.10121858554"),"CHSH")
    # Lipschitz coefficients for probability and unnormalized Bell excess.
    pLip=Q(sum(abs(x) for x in d[1:]),scale)
    wLip=sum(max(abs((3*j[t]+20*k[t])/(5*r)-2*d[t]) for r in (a,b))
             for t in (1,2,3,4))/scale
    check(pLip<Q(".58") and wLip<Q(".72"), "absolute coefficient sums")
    # Use pi<22/7, sqrt(204)<15 and exp(-25/2)<1/260000.
    check(sum(Q(25,2)**n/factorial(n) for n in range(40))>260000,
          "Gaussian tail")
    epsilon=max(Q(5,260000),Q(1,24*12**2))+153*16*Q(22,7)*Q(1,10000)**2
    check(epsilon<Q(".00037"),"maximum real coherence error")
    check(pl*(sl-2)>Q(".000494"), "nominal unnormalized gap")
    lowP=Q(".004889")-Q(".58")*Q(".00037")
    highP=Q(".004890")+Q(".58")*Q(".00037")
    lowW=Q(".000494")-Q(".72")*Q(".00037")
    check(Q(".00467")<lowP<=highP<Q(".00511"),"finite success")
    check(lowW>Q(".04")*Q(".00511"), "strict finite CHSH margin")
    print("GPSL pointwise boundary score = 128/81.")
    print("Ideal P in (.00488902072,.00488902073), CHSH in (2.10121858552,2.10121858554).")
    print("At L >= 10 sigma, d <= sigma/12 and G_N M/(nu L) <= 1e-4, "
          "P in (.00467,.00511), CHSH > 2.04.")


if __name__=="__main__":
    main()
