#!/usr/bin/env python3
"""Independent quadratures and direct CHSH for the finite shell.
Same nominal geometry as profile.py, without importing that certificate.
"""
import numpy as np
from scipy.integrate import quad
from scipy.special import eval_legendre,roots_legendre
from math import sqrt,pi,exp,expm1
from momentum import state,check_chsh

def angular():
    # Integrate the defining Poisson densities in polar angle, locally refined at the pole.
    def density(t,c):
        return (1-t*t)/((1-t)**2+2*t*(1-c))**1.5
    def moments(t,n):
        return quad(lambda x: eval_legendre(n,1-x)*density(t,1-x)/2,0,2,
                    points=[.00001,.0001,.001,.01,.1],epsabs=1e-12,epsrel=1e-12)[0]
    for n in [0,1,2,5,10,20]:
        for t in (0.,.88,.99):
            assert abs(moments(t,n)-t**n)<3e-12
    print('18 angular moments agree with the Poisson coefficients')

def energies():
    # Direct self multipole sum on an ordered pair of independently sampled radii.
    eps=1/40000.
    nodes,weights=roots_legendre(20)
    t=(nodes+1)/2
    z=.99**np.arange(1,2600)*(8/9-(8/9)**np.arange(1,2600))
    def energy(x,y):
        r=1-eps*x
        p=1-eps*(x+(1-x)*y)
        return 2*(1-x)/r*np.sum(z*z*(p/r)**np.arange(1,2600))
    E=sum(w1*w2*energy(x,y)/4 for w1,x in zip(weights,t) for w2,y in zip(weights,t))
    # Cross via Fourier-Laplace pairing, with distance offset in the exponent.
    def radial(p,v):
        if p==0 or v==0:return exp(-1.00025*v)
        return exp((p-1.00025)*v)*(-expm1(-p*eps*v)/(p*eps*v))
    H=quad(lambda v: (8/9*radial(.99,v)+1/9*radial(0.,v)-radial(.88,v))**2,
           0,np.inf,epsrel=1e-12,epsabs=1e-12)[0]
    print('self',E,'cross',H,'k',H/E)
    assert abs(E-30.30697004006)<2e-10 and abs(H-29.03671018518)<2e-10
    return E,H/E

def direct(E,k,ratio):
    # Evaluate the actual rounded profiles and fixed measurement operators.
    N=48
    scale=sqrt(ratio*.51*6.67430e-11*(3e-13)**2*E/(6.62607015e-34/(2*pi)*.002))
    y=np.linspace(-.5,.5,N)*scale*.99262548
    L=.17634886*scale
    w=np.sin((np.arange(N)+1)*pi/49)*sqrt(2/49)
    matrix=state(y,w,L,k,1.)
    K=sqrt(4*pi)
    p=(np.arange(N)-5.5)*K/12
    F=np.exp(2j*pi*np.outer(np.arange(N)-23.5,np.arange(N)-5.5)/48)/sqrt(48)
    obs=[]
    for sign in [1,-1]:
        C=np.diag(np.repeat([77/85,-77/85,-1.,1.],12)).astype(complex)
        for i in range(12):
            C[i,i+12]=sign*(36/85)*np.exp(-1j*(K*p[i]-pi/4))
            C[i+12,i]=C[i,i+12].conj()
        obs.append(F@C@F.conj().T)
    return check_chsh(matrix,pi/4,*obs)

def main():
    angular()
    e,k=energies()
    for r in (.99995,1.,1.00005):
        s=direct(e,k,r)
        print('common scale ratio',r,'raw CHSH',s)
        assert s>2.0715

if __name__=='__main__':main()
