#!/usr/bin/env python3
"""Signed integer Taylor evolution for dimensionless local fields.
No optimization or matrix package is used in this certificate.
"""
from fractions import Fraction as Q
from math import factorial
from certify_paths import iv,I,S
from itertools import product

PULSES=[
    [(1516,50,0)],
    [(1555,50,0)],
    [(950,35,31),(950,25,-3),(950,55,-51)]
]
# Times have denominator 1000, drive strengths have denominator 100.
G=(2,0,0,-2)
HZ=(-50,50,50,-50)
ORDER=95

def scale_gen(v,a,b):
    # Return 100 times the master-equation derivative, in matrix-unit coordinates.
    re,im=v
    out=([],[])
    for i,j in product(range(4),repeat=2):
        x=4*i+j
        def hcomm(d):
            return ((HZ[i]-HZ[j])*d[x]+a*(d[4*(i^2)+j]-d[4*i+(j^2)])+
                    b*(d[4*(i^1)+j]-d[4*i+(j^1)]))
        dep=-25*(G[i]-G[j])**2
        out[0].append(dep*re[x]+hcomm(im))
        out[1].append(dep*im[x]-hcomm(re))
    return out

def propagate(x,t,a,b):
    # Horner form, with exact common denominator at every Taylor stage.
    assert 0<t and t*(500+2*abs(a)+2*abs(b))<=10*100000
    num=x
    ratio=1
    for j in range(ORDER,0,-1):
        der=scale_gen(num,a,b)
        ratio*=100000*j
        num=[[ratio*p+t*q for p,q in zip(base,z)] for base,z in zip(x,der)]
    return num,ratio

def certificate(ps):
    x=([1]*16,[0]*16)
    den=4
    for t,a,b in ps:
        x,r=propagate(x,t,a,b)
        den*=r
    N=ORDER+1
    tail=Q(10**N,factorial(N))/(1-Q(10,N+1))
    # e^10<3^10. Telescoping products in the entrywise supremum norm.
    err=len(ps)*tail*(3**10+1)**(len(ps)-1)/4
    assert err<Q(1,10**35)
    r,j=[[iv(Q(v,den)).widen(1) for v in part] for part in x]
    # Coordinates of the +/- blocks in the Bell basis. Entry uncertainties
    # were enlarged to one grid unit before any additions.
    Pp=(r[0]+r[3]+r[12]+r[15])/2
    Qp=(r[5]+r[6]+r[9]+r[10])/2
    Pm=(r[0]-r[3]-r[12]+r[15])/2
    Qm=(r[5]-r[6]-r[9]+r[10])/2
    ym=-(j[1]-j[2]-j[13]+j[14])
    yp=-(j[1]+j[2]+j[13]+j[14])
    xp=r[1]+r[2]+r[13]+r[14]
    xm=r[1]-r[2]-r[13]+r[14]
    pp,pm=Pp+Qp,Pm+Qm
    rp2=yp**2+(Pp-Qp)**2
    rm2=ym**2+(Pm-Qm)**2
    neg=( (rp2+xm**2).sqrt()-pm )/2
    conc=rp2.sqrt()-(pm**2-xm**2).sqrt()
    assert ((rm2+xp**2).sqrt()-pp).b<0
    assert (rm2.sqrt()-(pp**2-xp**2).sqrt()).b<0
    # Separate direct partial transpose test with a short vector. This
    # certifies a negative direction even without a block formula.
    v=[(1000,0),(-80,0),(80,0),(-1000,0)]
    rq=iv(0)
    for i,l in product(range(4),repeat=2):
        pos=4*((i&2)+(l&1))+(l&2)+(i&1)
        rq+=r[pos]*v[i][0]*v[l][0]
    rq=-rq/sum(a*a for a,_ in v)
    assert rq.a>S//10 and rq.b<=neg.a
    return neg,conc,rq

def main():
    for ps in PULSES:
        n,c,q=certificate(ps)
        print(ps,'N',n,'C',c,'direct N lower',q)
        assert n.a>1054*S//10000
    assert n.a>11114*S//100000 and c.a>22852*S//100000
if __name__=='__main__':
    main()
