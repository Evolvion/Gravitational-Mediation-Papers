#!/usr/bin/env python3
"""Check the adjoint witness against the forward Kraus calculation.
Dimensionless two-mode squeezed thermal examples, including arbitrary phases.
This is a numerical cross-check of the finite detector bound.
"""
import numpy as np
from itertools import product

theta=2*np.pi*np.arange(3)/3
F=np.exp(1j*np.outer(theta,np.arange(3)))/np.sqrt(3)
D0=F.conj().T[:2]
D1=np.array([[0,0,1],[0,0,0]])@F.conj().T
ops=[np.kron(a,b) for a,b in product([D0,D1],repeat=2)]
omega=np.kron(np.eye(2),np.array([[0,1],[-1,0]]))
eye=np.eye(9)
assert np.allclose(sum(a.conj().T@a for a in ops),eye)

def check(r,th,eta,phase):
    # Mean occupation th before two-mode squeezing, then pure loss eta.
    n=eta*(th+(1+2*th)*np.sinh(r)**2)
    m=eta*(1+2*th)*np.sinh(r)*np.cosh(r)
    d=m-n
    assert d>0
    V=(n+.5)*np.eye(4)+m*np.kron([[0,1],[1,0]],np.diag([1,-1]))
    assert np.min(np.linalg.eigvalsh(V+.5j*omega))>=-1.e-12
    # a=(q+ip)/sqrt(2), b=exp(i phase)*(q+ip)/sqrt(2).
    currents=np.sqrt(2)*np.array([[np.cos(x),-np.sin(x),np.cos(y+phase),-np.sin(y+phase)]
                                   for x,y in product(theta,repeat=2)])
    delta=currents[:,None,:]-currents[None,:,:]
    z=-.5*np.einsum('ijk,kl,ijl->ij',delta,V,delta)+.5j*(currents@omega@currents.T).T
    Z=np.max(abs(z))
    phi=phase+np.pi
    bell=np.array([1.,0.,0.,np.exp(1j*phi)])/np.sqrt(2)
    W=np.outer(bell,bell.conj())-np.eye(4)/2
    adj=sum(a.conj().T@W@a for a in ops)
    diag=np.array([(np.cos(phi+x+y)-2)/9 for x,y in product(theta,repeat=2)])
    assert np.max(abs(np.diag(adj)-diag))<2.e-15
    assert abs(np.linalg.norm(adj)**2-1.5)<1.e-14
    assert abs(np.linalg.norm(adj-np.diag(diag))-1)<1.e-14
    assert abs(np.trace(adj@z)/9-d)<2.e-14 and abs(np.sum(adj))<1.e-14
    bmax=3*d/(2*np.sqrt(2)*Z**2)
    for mult in [.1,1.,2.,25.]:
        b=mult*bmax
        state=np.exp(b*z)/9
        out=sum(a@state@a.conj().T for a in ops)
        value=(bell.conj()@out@bell).real-.5
        assert abs(np.trace(state@adj)-value)<3.e-15
        assert abs(value-b*d)<=np.sqrt(2)/3*b*b*Z*Z+2.e-15
        if mult<=1:
            assert value>=b*d/2>0
    return bmax,bmax*d/2

def main():
    n=0
    for args in product([.05,.2,.6,1.], [0.,.01,.03],[.05,.4,1.],np.arange(19)*2*np.pi/19):
        check(*args)
        n+=1
    print(n,'Gaussian instances x four coupling strengths, forward and adjoint agree')
    b,e=check(.2,0.,1.,0.)
    print('r=.2 vacuum input, no loss, g^2 %.10g lower excess %.10g'%(b,e))

if __name__=='__main__': main()
