#!/usr/bin/env python3
"""Paper II. Exact lower bound for the long-grid score and equal-ball crossings.

All calculations, including the tridiagonal eigenvalue counts, are integer
or rational. The limiting argument producing a finite register is in the text.
"""
from functools import lru_cache
from math import isqrt
from threshold import F, Q, PI0, PI1, U, U1, ceildiv, down, up, eneg, root

LOW = F('0.14798844')
H = F('9.89')
BINS = 4096


@lru_cache(maxsize=16384)
def avg(h,n,j):
    """Bounds in units 1/Q on the midpoint rule plus its second-order term.

    This returns an approximate bin *mean*. The integrated Taylor error
    is charged once in the score and in the split obstruction.
    """
    assert j>=0
    x=h*(2*j+1)**2/(4*n*n)
    l,r=eneg(x)
    c=1+(2*x-1)*h/(12*n*n)
    assert c>0
    a,b=root(h/PI1)[0],root(h/PI0)[1]
    return down(c*a*l/Q), up(c*b*r/Q)


def sturm(diag,off):
    """Lower bound on twice the sum of absolute eigenvalues of an integer
    symmetric tridiagonal. Test half-integer shifts so no minor vanishes.
    """
    d=len(diag)
    assert len(off)==d-1
    radius=max(abs(x)+abs(y)+abs(z)
               for x,y,z in zip(diag,[0]+off,off+[0]))
    squares=[0]+[4*x*x for x in off]
    def count(k):
        a,b,v=0,1,0
        for x,y in zip(diag,squares):
            a,b=b,(2*(x-k)-1)*b-y*a
            v+=((a<0)!=(b<0))
        return v
    total=0
    for i in range(d):
        l,r=-radius-1,radius
        while r>l+1:
            k=(l+r)//2
            if count(k)<=i:
                l=k
            else:
                r=k
        total+=max(0,2*abs(r)-1)
    return total


def grid():
    h,n=H,BINS
    v0,v1=eneg(LOW*h)
    total=error=0
    for i in range(n):
        diag,off=[0]*5,[0]*4
        for j in range(4):
            t=(j-2)*n+i
            l,r=avg(h,n,max(t,-1-t))
            x,y=l*v0//Q,ceildiv(r*v1,Q)
            diag[j]+=l
            diag[j+1]-=l
            off[j]=x
            error+=2*(r-l+y-x)
        total+=sturm(diag,off)
    # The matrix here is twice the single signed Bob coefficient.
    # Combine the two equal norms, then charge midpoint remainder and tails.
    assert 3*F(eneg(4*h)[1],Q)<F(1,10**16)
    assert error*10**17<n*Q
    loss=3*20*h*h/(48*n**4)+F(1,10**16)
    margin=F(total-2*error,2*n*Q)-2-loss
    print('Long grid at u =',LOW,'and h =',h)
    print('  lower bound on 10^12 (S-2):',margin*10**12//1)
    assert margin>F(16,10**10)
    return margin

def obstruction():
    """A dual lower bound valid simultaneously for EVERY split and weight
    in the unprojected diagonal Gram test, with orthogonal integer shifts.
    """
    h,u,n=F(8),F('0.14937'),512
    v0,v1=eneg(u*h)
    total=error=0
    for i in range(n):
        f=[]
        for j in range(4):
            t=(j-2)*n+i
            l,r=avg(h,n,max(t,-1-t))
            f.append(l)
            error+=r-l
        z=[x-y for x,y in zip(f+[0],[0]+f)]
        b=[v0*x//Q for x in f]
        # Iterate solely to find candidate dual coefficients.
        w=[max(1,(x+y)//2) for x,y in zip(f+[0],[0]+f)]
        for _ in range(40):
            d=[x*y//(y+t) for x,y,t in zip(b,w,w[1:])]
            e=[x-y for x,y in zip(b,d)]
            w=[max(1,isqrt(x*x//4+y*y+t*t)) for x,y,t in zip(z,d+[0],[0]+e)]
        s=[Q*x//(y+t) for x,y,t in zip(b,w,w[1:])]
        scale=max([Q]+[isqrt(x*x+y*y)+1 for x,y in zip(s+[0],[0]+s)])
        s=[x*Q//scale for x in s]
        for x,y,t in zip(z,s+[0],[0]+s):
            assert y*y+t*t<=Q*Q
            total+=abs(x)*isqrt(Q*Q-y*y-t*t)
        total+=2*sum(x*y for x,y in zip(s,b))
    # Coefficient of any omitted or perturbed density is bounded by 2.
    loss=2*(F(error,Q*n)+F(20*h*h,48*n**4)+F(eneg(4*h)[1],Q))
    margin=F(total,2*Q*Q*n)-1-loss
    print('Split obstruction at u =',u,'and h =',h)
    print('  lower bound on 10^9 (integral - 1):',margin*10**9//1)
    assert margin>F(3,10**6)


def gap_sign(u,g):
    """Enclose the sign test for the equal-ball supremum from Paper I."""
    k0,k1=root(1/(1+u))
    l,r=root(g*(4+g))
    a,b=down(2/(2+g+r)),up(2/(2+g+l))
    assert 0<a<=b<Q and F(b,Q)**3<k0<=k1<F(a,Q)
    x,y=Q,Q
    lo=hi=0
    for _ in range(600):
        x,y=x*a*a//(Q*Q),ceildiv(y*b*b,Q*Q)
        lo+=x*Q*Q//(up(k1)*Q-a*x)
        hi+=ceildiv(y*Q*Q,down(k0)*Q-b*y)
    # First omitted term <= last upper bound times (b/Q)^2.
    hi+=ceildiv(y*Q*Q*b*b,(down(k0)*Q-b*y)*(Q*Q-b*b))
    if (F(a,Q)-k1)*lo>Q:
        return 1
    assert (F(b,Q)-k0)*hi<Q
    return -1


def geometry():
    for u,x in ((LOW,19520803677),(U1,19520839975),
                (F('.14798865'),19520851318),(U,19523426254)):
        assert gap_sign(u,F(x,10**13))==1
        assert gap_sign(u,F(x+1,10**13))==-1
        l,r=root(1/(1+u))
        k=l*10**12//1
        assert k<l*10**12<=r*10**12<k+1
        print(f'u={u}: 0.{k:012} < k < 0.{k+1:012}; '
              f'0.{x:013} < crossing gap/R < 0.{x+1:013}')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Assertions required. Run without -O.")
    grid()
    obstruction()
    geometry()
