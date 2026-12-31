#!/usr/bin/env python3
"""Paper II. Large-C exclusion on the narrow rectangle, integer checks.
A C++17 compiler supporting __int128 is used for the inner sums only.
"""
from collections import defaultdict, Counter
from fractions import Fraction as F
from math import comb
from pathlib import Path
import os
import subprocess as sp
from tempfile import TemporaryDirectory
from threshold import Q, eneg, gaussian, PI1, U1

U = U1
C_MIN = 5000
SCALE = 10**18
ARCS = [(0, 5), (5, 9), (9, 10)]


def rectangles():
    # Only the choice of cells uses this heuristic estimate of the margin.
    def divide(l, r, a, b):
        dist = max(l-F('9.8874'), F('9.8874')-r, 0)
        margin = F(15, 10**8)+F('0.000105')*dist**2+F('.016')*(a-1)**2
        hcost = 3*F(3, 8)*((r-l)/l)**2
        qcost = F('0.018')*(b-a)**2
        if hcost+qcost <= margin*F('0.52'):
            n=512
            while margin*n*n < 7:
                n*=2
            yield l, r, a, b, n
        elif hcost > qcost:
            m=(l+r)/2
            yield from divide(l,m,a,b)
            yield from divide(m,r,a,b)
        else:
            m=(a+b)/2
            yield from divide(l,r,a,m)
            yield from divide(l,r,m,b)
    yield from divide(F('9.25'), F('10.5'), F(1), F(17,16))


def sources(cells):
    jobs=defaultdict(set)
    for l,r,a,b,n in cells:
        for h in (l,r):
            jobs[h,n].update([a,b])
    index=[]
    rows=[]
    for (h,n),qs in sorted(jobs.items()):
        g=gaussian(h,n)
        m=(len(g)-n)//2
        assert m >= 3*n//2 and n%2==0 and Q%SCALE==0
        # The omitted edges and quantization loss are charged separately.
        f=[x//(Q//SCALE) for x in g[m:m+3*n//2]]
        mass=2*sum(f)
        lost=F(sum(g),Q)-F(mass,SCALE)
        assert lost>=0
        rows.append(f'{n} {len(qs)}')
        rows.append(' '.join(map(str,f)))
        for q in sorted(qs):
            x=(q*q-1)/(q*q+1)
            rows.append(f'{x.numerator} {x.denominator}')
            index.append((h,q,n,mass,lost))
    return index,'\n'.join(rows)+'\n'


def cubics(cells):
    index,data=sources(cells)
    with TemporaryDirectory(prefix='bell-cubics-') as tmp:
        exe=Path(tmp)/'angles'
        src=Path(__file__).with_name('angle_bound.cpp')
        sp.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',str(src),'-o',str(exe)],check=True)
        result=sp.run([str(exe)],input=data,text=True,stdout=sp.PIPE,check=True)
    env={}
    for (h,q,n,mass,loss),row in zip(index,result.stdout.splitlines(),strict=True):
        check,*v=map(int,row.split())
        assert check==mass and len(v)==12 and min(v)>0
        B=[v[i:i+4] for i in range(0,12,4)]
        env[h,q,n]=(loss,B)
    return env


def elevation(v,k):
    lo=len(v)-1
    return [sum(comb(lo,j)*comb(k-lo,i-j)*v[j] for j in range(max(0,i-k+lo),min(i,lo)+1))/comb(k,i)
            for i in range(k+1)]


def piece(B,lo,hi):
    # Squared normalized support and the square of the coordinate z,
    # expressed in degree-six Bernstein form.
    z=[F(lo*lo,100),F(lo*hi,100),F(hi*hi,100)]
    y=[F(j,SCALE) for j in B]
    b2=[sum(comb(3,k)*comb(3,j-k)*y[k]*y[j-k] for k in range(max(0,j-3),min(3,j)+1))/comb(6,j) for j in range(7)]
    return list(zip(elevation(z,6),b2))


def bisect(poly):
    left,right=[],[]
    while poly:
        left.append(poly[0])
        right.append(poly[-1])
        poly=[((x+y)/2,(s+t)/2) for (x,s),(y,t) in zip(poly,poly[1:])]
    return left,right[::-1]


def vertex(h,q,n,h0,h1,q0,q1,env):
    loss,B=env[h,q,n]
    boost=(q0+q1)**2/(4*q0*q1)
    v=F(eneg(2*U*h)[1],Q)*boost
    assert 0<v<1
    v*= (2*q/(1+q*q))**2
    # Extra symmetric smearing over three phases. Averages out differences
    # one and two at any frequency >=2*C_MIN*h0.
    Es=5*h*h/n**4+F(1,10**12)
    Eh=F(3,8)*((h1-h0)/h0)**2
    Ec=2*PI1**2*F(1415,1000)*h/(27*C_MIN**2*h0**2)
    slack=1-3*(Es+Eh+Ec+loss)
    assert 0 < slack < 1
    # For B(z)^2 <= A*z^2+D*(1-z^2) and A+vD=slack,
    # feasible D belongs to the intersection of 7 half-lines per piece.
    lower,upper=F(0),slack/(2*v)
    pending=[(piece(b,l,r),0) for b,(l,r) in zip(B,ARCS)]
    while pending:
        poly,depth=pending.pop()
        l,r=lower,upper
        for x,y in poly:
            den=1-(1+v)*x
            rhs=y-slack*x
            if den>0:
                l=max(l,rhs/den)
            elif den<0:
                r=min(r,rhs/den)
            elif rhs>0:
                l,r=1,0
        if l<=r:
            lower,upper=l,r
        elif depth<8:
            pending.extend((p,depth+1) for p in bisect(poly))
        else:
            return False
    return True


def main():
    cells=list(rectangles())
    counts=Counter(c[-1] for c in cells)
    assert sum((r-l)*(b-a) for l,r,a,b,n in cells) == F(5,64)
    assert len(cells)==856 and set(counts)=={512,1024,2048,4096,8192}
    assert F(1415,1000)**2>2
    print('Rectangles per spline resolution:',sorted(counts.items()),flush=True)
    print('Cells:',len(cells),'corners:',4*len(cells))
    env=cubics(cells)
    print('Distinct vertex inputs:',len(env),flush=True)
    bad=[]
    for l,r,a,b,n in cells:
        if not all(vertex(h,q,n,l,r,a,b,env) for h in (l,r) for q in (a,b)):
            bad.append((l,r,a,b,n))
    print('Failed',len(bad),'out of',len(cells),flush=True)
    for row in bad[:6]: print(' ',list(map(float,row)))
    assert not bad
    print('All angular bounds verified at u =',U,'for C >=',C_MIN)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    main()
