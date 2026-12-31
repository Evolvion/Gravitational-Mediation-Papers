#!/usr/bin/env python3
"""Fourier-basis Bell designs. Independent full-state comparisons require NumPy."""
from math import pi, sqrt, cos, sin, exp, hypot, atan2, erf, erfc
import numpy as np

def spin(alpha):
    return np.array([[0,np.exp(-1j*alpha)],[np.exp(1j*alpha),0]])
Z=np.diag([1.,-1.])

def state(y,w,L,k,C):
    """Literal product and diagonal channel, basis (Alice index, Bob index)."""
    N=len(y)
    x=np.repeat([0.,L],N)
    y2=np.tile(y,2)
    a=np.tile(w,2)/sqrt(2)
    dx=x[:,None]-x[None,:]
    dy=y2[:,None]-y2[None,:]
    m=k*x*y2
    return np.outer(a,a.conj())*np.exp(-C*(dx**2+dy**2+2*k*dx*dy)/2+1j*(m[:,None]-m[None,:]))

def check_chsh(rho,alpha,B0,B1):
    for B in (B0,B1):
        assert np.max(abs(B-B.conj().T))<4e-11
        assert np.max(abs(B@B-np.eye(len(B))))<5e-11
    assert abs(rho.trace()-1)<5e-12
    op=np.kron(Z,B0+B1)+np.kron(spin(alpha),B0-B1)
    return (op.T*rho).sum().real

def dotparts(N,m,k,C=1.,flat=False):
    """Real Fourier sums using autocorrelations. N=4R, K²=πm."""
    assert N%4==0 and 0<k<=1 and C>=1
    R=N//4
    t=(np.arange(R)-(R-1)/2)*2*pi/N
    d=np.arange(1-N,N)
    w=np.sin(pi*(np.arange(N)+1)/(N+1)) if not flat else np.ones(N)
    w/=np.linalg.norm(w)
    r=np.correlate(w,w,mode='full')
    b=r*np.exp(-C*pi*d**2/(8*m))/N
    A=(np.cos(np.outer(t,d))@b).sum()
    D=(np.cos(np.outer(t+pi,d))@b).sum()
    E=(1-A-D)/2
    G=(np.cos(np.outer(t,d-2*m))@(r*np.exp(-C*pi*((d-2*m)**2/(8*m)+m*(1/k**2-1)/2))/N)).sum()
    return A,D,E,G

def fourier(N,m,k,t,C=1.,flat=False,full=True):
    """t=tan(theta/2) is fixed in advance. Centering cancels reverse transfers."""
    alpha=pi/4
    c=(1-t**2)/(1+t**2)
    s=2*t/(1+t**2)
    A,D,E,G=dotparts(N,m,k,C,flat)
    formula=2*(c*(A-E)+s*G+E-D)
    if not full:
        return formula
    R=N//4
    K=sqrt(pi*m)
    h=pi/(2*K)
    L=K/k
    y=h*(np.arange(N)-(N-1)/2)
    w=np.sin(pi*(np.arange(N)+1)/(N+1)) if not flat else np.ones(N)
    w/=np.linalg.norm(w)
    mat=state(y,w,L,k,C)
    p=(np.arange(N)-(R-1)/2)*K/R
    F=np.exp(1j*np.outer(y,p))/sqrt(N)
    # First R Fourier vectors pair with the next R. Every other outcome counts.
    bob=[]
    for sign in [1,-1]:
        B=np.diag(np.repeat([c,-c,-1.,1.],R)).astype(complex)
        for j in range(R):
            phi=K*p[j]-alpha
            B[j,j+R]=sign*s*np.exp(-1j*phi)
            B[j+R,j]=B[j,j+R].conj()
        bob.append(F@B@F.conj().T)
    score=check_chsh(mat,alpha,*bob)
    assert abs(score-formula)<2e-11,(score,formula)
    return score

# t pairs are rational preselected angles. See certify_paths.py.
EXAMPLES=[(24,3,970,2,7),(32,4,970,1,4),(48,4,950,2,9),(64,4,950,7,30),
          (96,5,940,1,6),(192,6,935,1,8),(512,6,934,1,8)]
def main():
    for N,m,k,u,v in EXAMPLES:
        a=fourier(N,m,k/1000,u/v)
        print('2 x %d  k=%.3f  m=%d  t=%d/%d  score %.12f'%(N,k/1000,m,u,v,a))
    rng=np.random.default_rng(12801)
    for i in range(100):
        N=int(rng.integers(1,16))*4
        m=rng.uniform(.4,10)
        C=rng.uniform(1,3)
        k=rng.uniform(.6,1)
        t=rng.uniform(.05,.46)
        fourier(N,m,k,t,C,bool(i%2))
    print("100 additional full-matrix comparisons, including noninteger m and flat inputs, passed")

if __name__=='__main__':
    main()
