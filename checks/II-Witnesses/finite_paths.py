#!/usr/bin/env python3
"""Paper II. Seven finite, unfiltered tests with rational preparation data.

Only the chosen path coordinates and weights come from a numerical search.
Recompute a lower bound from scratch with Python integers and Fractions.
The contraction test is valid regardless of convergence of the iteration.
"""
from math import isqrt
from threshold import F, Q, eneg, phase, root

# k, K, a, quarter turns of Alice's second observable, y, w.
# The first three entries and y are in units 10^-5. Normalize w in l^2.
# For a=1/2 reflect both lists about y=0, using the same real amplitudes.
DATA = [
    (99787, 1100235, 10944, 0,
     [-556797, 530079, 556797], [35484, 66109, 66109]),
    (99050, 706300, 50000, 0,
     [332545, 373755], [1, 1]),
    (98633, 571326, 50000, 0,
     [24601, 546781, 595870], [45952, 38003, 38003]),
    (97476, 552317, 50000, 0,
     [201196, 251177, 301140, 351121], [27469, 41779, 41779, 27469]),
    (96444, 382450, 50000, -1,
     [34638, 102536, 169262, 234889, 300471, 365351],
     [29610, 31127, 32411, 31599, 27577, 18571]),
    (95430, 379276, 50000, 0,
     [32064, 96560, 162130, 227931, 293710, 358893, 424013, 488647],
     [29071, 28280, 27275, 26601, 26024, 24493, 20892, 13784]),
    (94509, 398959, 50000, 1,
     [30043, 90002, 149938, 210122, 270821, 331829, 393071, 454323,
      515689, 577042, 638675, 700411],
     [24621, 24364, 23904, 23253, 22433, 21586, 20836, 20004,
      18787, 16756, 13450, 8367]),
]
MINIMA = [180,75,12,39,13,14,29]
S = 10**14


def gaussian(x):
    """Absolute error below 100/Q, even outside the central range."""
    assert x>=0
    if x>55:
        assert eneg(F(55))[1]<=2
        return F(1,Q)
    l,r=eneg(x)
    assert r-l<100
    return F(l,Q)


def wave(t):
    """Return exp(i t) with absolute complex error < 1e-18."""
    assert abs(t)<=256
    c,s=phase(abs(t)/128)
    for _ in range(7):
        c,s=(c*c-s*s)//Q,2*c*s//Q
    # Error in Q units starts at 4 and grows by at most 3 e + 2.
    assert 5*3**7*10**18<Q
    return F(c,Q),F(s if t>=0 else -s,Q)


def real_forms(case):
    kk,KK,aa,rot,ys,w=case
    k,K,a=[F(x,100000) for x in (kk,KK,aa)]
    b=1-a
    if aa==50000:
        ys=[-y for y in reversed(ys)]+ys
        w=w[::-1]+w
    y=[F(x,100000) for x in ys]
    n=len(w)
    assert len(set(y))==n==len(y) and 0<k<=1 and 0<a<1
    norm=sum(x*x for x in w)
    amp=root(a*b)[0]
    def exchange(i,j):
        d=y[i]-y[j]
        g=amp*gaussian(((d-K)**2+K*K*(1/(k*k)-1))/2)
        c,s=wave(-K*y[j])
        c,s={0:(c,s),1:(-s,c),-1:(s,-c)}[rot]
        return g*c,g*s
    for sign in (-1,1):
        H=[[0]*(2*n) for _ in range(2*n)]
        for i in range(n):
            for j in range(i+1):
                d=y[i]-y[j]
                u,v=wave(K*d)
                f=gaussian(d*d/2)
                r,s=exchange(i,j)
                t,z=exchange(j,i)
                factor=F(S*w[i]*w[j],norm)
                x=factor*(f*(a-b*u)+sign*(r+t))//1
                yij=factor*(-b*f*v+sign*(s-z))//1
                assert i!=j or yij==0
                H[i][j]=H[j][i]=H[i+n][j+n]=H[j+n][i+n]=x
                H[i+n][j]=H[j][i+n]=yij
                H[i][j+n]=H[j+n][i]=-yij
        assert H==list(map(list,zip(*H)))
        yield H


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def product(A,B):
    # Row inner products. When B is symmetric, this is AB.
    return [[dot(x,y) for y in B] for x in A]


def response(H):
    n=len(H)
    scale=max(sum(map(abs,x)) for x in H)
    B=[[S*a//scale for a in x] for x in H]
    # Seek the sign matrix by a rounded polynomial iteration. Symmetrize.
    for _ in range(36):
        cube=product(B,product(B,B))
        for i in range(n):
            for j in range(i+1):
                B[i][j]=B[j][i]=(6*B[i][j]*S*S-cube[i][j]-cube[j][i])//(4*S*S)
    # The norm of symmetric B is at most the square root of the largest
    # absolute row sum of B^2. The real representation doubles trace norms.
    bound=isqrt(max(sum(map(abs,x)) for x in product(B,B)))+1
    tr=sum(dot(x,y) for x,y in zip(H,B))
    # Each real component has error <= 2/S. Bound its trace norm by the
    # sum of absolute entries. The trial contraction need not be complex-linear.
    return F(tr,2*bound*S)-F(n*n,S)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Assertions required. Run without -O.")
    for case,minimum in zip(DATA,MINIMA,strict=True):
        n=len(case[-1])*(2 if case[2]==50000 else 1)
        score=sum(response(M) for M in real_forms(case))
        assert score>2+F(minimum,10**6),(n,score)
        print(f'N={n:2d}, k=0.{case[0]}, S > 2.{((score-2)*10**9)//1:09d}')
