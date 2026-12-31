#!/usr/bin/env python3
"""The 2 by 2M construction proposed on pp. 1–2 of the supplied review.
Includes exact finite correction, mirror phases, nonuniform weights and angles.
"""
from math import sqrt,pi,cos,sin,exp,atan2,hypot
import numpy as np
from momentum import state,check_chsh

def XY(L,k,C):
    # Stable expressions also at large L, large C and small k.
    delta=pi/(k*L)
    mu=exp(-C*delta**2/2)
    def val(d):
        return exp(-C*(L*L+d*d-2*k*L*d)/2)
    X=(2*val(L)+val(L-delta)+val(L+delta))/4
    Y=(2*val(-L)-val(-L-delta)-val(-L+delta))/4
    return mu,X,Y

def blocks(L,k,C,w,angles=None,alpha=pi/4,center=True,full=False):
    """Bob uses pi/2 + phase[n-1] - alpha within each matched block."""
    M=len(w)
    w=np.array(w,dtype=float)
    w=w/np.linalg.norm(w)
    mu,X,Y=XY(L,k,C)
    delta=pi/(k*L)
    n=np.arange(M,dtype=float)-((M-1)/2 if center else 0)
    ph=k*n*L*L
    corr=X-Y*np.cos(ph[1:]+ph[:-1]-2*alpha)
    z=mu*(w[1:]**2+w[:-1]**2)/2
    x=corr*w[1:]*w[:-1]
    if angles is None:
        angles=np.ones(M-1)*pi/4
    angles=np.broadcast_to(angles,(M-1,))
    exact=mu*(w[0]**2+w[-1]**2)+2*sum(z*np.cos(angles)+x*np.sin(angles))
    if full:
        y=(n[:,None]*L+np.array([delta/2,-delta/2])).ravel()
        rho=state(y,np.repeat(w,2)/sqrt(2),L,k,C)
        F=np.kron(np.eye(M),np.array([[1.,1.],[1.,-1.]])/sqrt(2))
        obs=[]
        for sign in [1,-1]:
            B=np.zeros((2*M,2*M),complex)
            B[0,0]=1.
            B[-1,-1]=-1.
            for j in range(1,M):
                s=2*j
                a=s-1
                t=angles[j-1]
                phi=pi/2+ph[j-1]-alpha
                B[s,s]=cos(t)
                B[a,a]=-cos(t)
                B[s,a]=sign*sin(t)*np.exp(-1j*phi)
                B[a,s]=B[s,a].conj()
            obs.append(F@B@F.T)
        matrix_score=check_chsh(rho,alpha,*obs)
        assert abs(matrix_score-exact)<3e-11,(matrix_score,exact)
        return matrix_score
    return exact

def uniform(L,k,C,M,opt_angle=False):
    mu,X,_=XY(L,k,C)
    core=2*hypot(mu,X) if opt_angle else sqrt(2)*(mu+X)
    return 2*mu/M+(1-1/M)*core

def mode(L,k,C,M,angle):
    mu,X,_=XY(L,k,C)
    A=2*mu*cos(angle)*np.eye(M)
    A[0,0]+=mu*(1-cos(angle))
    A[-1,-1]+=mu*(1-cos(angle))
    d=X*sin(angle)*np.ones(M-1)
    A+=np.diag(d,1)+np.diag(d,-1)
    e,v=np.linalg.eigh(A)
    return e[-1],abs(v[:,-1])

def maximize(f,lo,hi,iterations=65):
    # A reproducible one-dimensional search, not a proof of global optimality.
    for _ in range(iterations):
        l=lo+(hi-lo)*.3819660112501051
        r=hi-(hi-lo)*.3819660112501051
        if f(l)>f(r):
            hi=r
        else:
            lo=l
    return f((lo+hi)/2),(lo+hi)/2

def best(M,k):
    return maximize(lambda L:uniform(L,k,1.,M),2.,25.)

def crossing(M):
    a,b=.96,.99998
    for _ in range(46):
        k=(a+b)/2
        if best(M,k)[0]>2: b=k
        else: a=k
    return b,best(M,b)[1]

def main():
    rng=np.random.default_rng(705)
    worst=0.
    for M in range(1,12):
        for j in range(26):
            L=rng.uniform(1,9)
            k=rng.uniform(.8,1)
            C=rng.uniform(1,3)
            alpha=rng.uniform(-2,2)
            center=bool(j%2)
            if j%3==0:
                L=rng.uniform(1.82,2.4) # probe the normally omitted reverse term
            blocks(L,k,C,rng.random(M),rng.uniform(0,pi/2,M-1),alpha,center,True)
            got=blocks(L,k,C,np.ones(M),full=True)
            worst=max(abs(got-uniform(L,k,C,M)),worst)
    assert worst<2e-11
    print('572 direct matrix comparisons, max centered-uniform residual %.3g'%worst)
    print('M | peak at k=.999 | peak at k=.99 | numerical crossing | L there')
    for M in [2,3,4,10,10**9]:
        print('%d | %.8f | %.8f | %.9f | %.7f'%(M,best(M,.999)[0],best(M,.99)[0],*crossing(M)))
    # An uncentered reverse contribution becomes visible at short L.
    L,k,C,M=1.86,.995,1.,3
    print('L=1.86, M=3, uncentered alpha=0 shift %.8g' %
          (blocks(L,k,C,np.ones(M),alpha=0.,center=False,full=True)-uniform(L,k,C,M)))
    for M in [3,4,10,20]:
        k=.99
        L=best(M,k)[1]
        mu,X,Y=XY(L,k,1.)
        s=np.sin(np.arange(1,M+1)*pi/(M+1))
        a=atan2(X,mu)
        h,v=mode(L,k,1.,M,a)
        sc=blocks(L,k,1.,v,a,full=True)
        assert abs(h-sc)<2e-11
        print('M=%d, k=.99, L=%.7f, uniform 45deg %.8f, sine 45deg %.8f, common-angle eigenmode %.8f' %
              (M,L,uniform(L,k,1.,M),blocks(L,k,1.,s,full=True),sc))
    print("Crossings are estimates for this one construction.")
if __name__=='__main__':
    main()
