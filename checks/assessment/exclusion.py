#!/usr/bin/env python3
"""Independent full-matrix diagnostics for the two-against-many exclusion.
The universal statement uses the proof in exclusion.tex, not the sampled states.
"""
import numpy as np
from math import sqrt,pi,exp,cosh
from scipy.special import expit
from scipy.integrate import quad_vec
from itertools import product
from momentum import spin
I=np.eye(2)
Z=np.diag([1.,-1.])
X=spin(0)
Y=spin(pi/2)

def trnorm(A):
    return sum(abs(np.linalg.eigvalsh(A)))

def matrix(C,h,noise,a,y,w):
    """Literal product and complex joint channel including Bob-relative phases."""
    K=sqrt(2*C*h)
    k=1/sqrt(1+noise/(C*C))
    L=K/k
    n=len(w)
    dy=np.tile(y,2)
    dx=np.repeat([0.,L],n)
    inp=np.kron(np.sqrt([a,1-a]),w)*np.exp(1j*k*dx*dy)
    diff=lambda x:x[:,None]-x[None,:]
    u,v=diff(dx),diff(dy)
    return np.outer(inp,inp.conj())*np.exp(-.5*C*(u*u+v*v+2*k*u*v))

def extension(C,h,noise,a,y,w):
    # Work in units of sqrt(C) for the integral. The branch phases use physical p.
    K=sqrt(2*C*h)
    kappa=sqrt(2*h)
    V=exp(-h*noise)
    b=1-a
    f=lambda p: exp(-p*p/2)/sqrt(2*pi)
    def pi0(q):
        return expit(np.log(a/b)-kappa*q+h)
    def g(q):
        return a*f(q)+b*f(q-kappa)
    def diag(q):
        # z00,z01=z10,z11. The second prescription saturates one population.
        p=pi0(q)
        d=p*(1-p) if h<=1.5 else min(p,1-p)
        return np.maximum([p-d,d,1-p-d],0.)
    def chi(q):
        r=diag(q); s=diag(q+kappa)
        p0=pi0(q); p1=1-pi0(q+kappa)
        if p0*p1<1e-14:
            return 0. # negligible tail only, checked by the full marginal below
        overlap=(sqrt(r[0]*s[1])+sqrt(r[1]*s[2]))/sqrt(p0*p1)
        assert overlap>V-1e-8,(overlap,V,h,a,q)
        return V*np.exp(-1j*K*sqrt(C)*q)/overlap
    def integrand(p):
        # The three ancilla vectors have unit norm and the required adjacent overlaps.
        e=np.eye(3,dtype=complex)
        for t in (0,1):
            z=chi(p+t*kappa)
            e[t+1]=np.conjugate(z)*e[t]+sqrt(max(0,1-abs(z)**2))*e[t+1]
        rows=[]
        for i,j in product(range(2),repeat=2):
            q=p+(i+j)*kappa
            val=sqrt(g(q)*diag(q)[i+j])
            rows.append(np.outer(val*w*np.exp(1j*sqrt(C)*q*y),e[i+j]))
        M=np.vstack(rows)
        return M@M.conj().T
    # Include the branch changes of min(p,1-p) explicitly.
    points=[(np.log(a/b)+h)/kappa-j*kappa for j in (0,1,2)]
    ext,err=quad_vec(integrand,-11-2*kappa,11,points=points,epsabs=4e-11,epsrel=4e-11)
    assert err<2e-9 and abs(np.trace(ext)-1)<2e-11
    assert np.min(np.linalg.eigvalsh(ext))>-1e-11
    n=len(w)
    t=ext.reshape(2,2,n,2,2,n)
    for i in [0,1]:
        red=np.trace(t,axis1=i,axis2=i+3).reshape(2*n,2*n)
        dif=np.max(abs(red-matrix(C,h,noise,a,y,w)))
        assert dif<1e-9,(dif,C,h,noise,a)
    return dif

def correlation_test(C,h,noise,a,y,w,rng):
    # Directly sample the real Hilbert space, then compare its action with
    # the exact matrix, separate Helstrom optimizations and the scalar inequalities.
    from scipy.special import roots_legendre
    nodes,weights=roots_legendre(450)
    K=sqrt(2*C*h)
    kappa=sqrt(2*h)
    phase=K*sqrt(C)
    x=nodes*(11+kappa/2)+kappa/2
    f=lambda t:np.exp(-.5*t*t)/sqrt(2*pi)
    b=1-a
    g=a*f(x)+b*f(x-kappa)
    P=a*f(x)/g
    Q=1-P
    wt=weights*(11+kappa/2)*g
    v=lambda t: np.exp(1j*sqrt(C)*np.outer(t,y))*w[None,:]
    U=v(x)
    z=(P-Q)[:,None]*U
    v1=(P*np.exp(1j*phase*x))[:,None]*v(x+kappa)
    v2=(Q*np.exp(-1j*phase*(x-kappa)))[:,None]*v(x-kappa)
    W1,W2=v1+v2,1j*(v2-v1)
    gain=2*sqrt(a*b)*exp(-h*noise)
    vectors=np.array([W1*gain,W2*gain,z])
    gram=np.einsum('ipk,jpk,p->ij',vectors.conj(),vectors,wt).real
    assert np.linalg.eigvalsh(gram)[-2:].sum()<=1+3.e-10
    R=4*a*b
    J=(wt*P*Q).sum()/(a*b)
    assert abs(1-R*J-gram[2,2])<2e-10
    mu=abs(a-b)
    v0=exp(-2*h*noise)
    assert J/v0+J/4>=1.05+.26*mu**2-1.e-10
    assert np.linalg.eigvalsh(gram[:2,:2])[-1]<=gain**2*(1-.47*R*J)+2.e-10
    assert np.linalg.norm(gram[:2,2])<=gain*(.136*mu+.414*R*J)+2.e-10
    n=len(w)
    r=matrix(C,h,noise,a,y,w).reshape(2,n,2,n)
    correl=np.array([np.einsum('ab,biaj->ij',pauli,r) for pauli in (X,Y,Z)])
    for _ in range(3):
        directions=np.linalg.qr(rng.normal(size=(3,3)))[0].T
        total=0.
        for u in directions[:2]:
            H=np.einsum('i,ijk->jk',u,correl)
            lam,O=np.linalg.eigh(H)
            B=(O*np.sign(lam))@O.conj().T
            T=np.einsum('ijk,kj->i',correl,B).real
            direct=np.einsum('ipk,pk,p->i',vectors.conj(),U@B.T,wt).real
            assert np.max(abs(T-direct))<4.e-10,(T,direct)
            assert trnorm(H)**2<=u@gram@u+3.e-10
            total+=trnorm(H)**2
        assert total<1+1.e-9
    return np.linalg.eigvalsh(gram)[-2:].sum()

def main():
    rng=np.random.default_rng(99872)
    def sample(n):
        y=rng.uniform(-2,2,n)
        w=rng.normal(size=n)+1j*rng.normal(size=n)
        return y,w/np.linalg.norm(w)
    dif=[]
    for h in (.18,1.,1.5,1.501,1.8,2.):
        for a in (.12,.5,.89):
            dif.append(extension(rng.uniform(1,1.5),h,.2,a,*sample(3)))
    print('18 positive symmetric extensions, both marginals, max residual %.3g'%max(dif))
    bounds=[]
    for h in (2.,2.05,2.3,2.8,3.8,5.,7.,10.):
        for a in (.003,.1,.33,.5,.71,.99):
            for C in (1.,1.63,2.5):
                bounds.append(correlation_test(C,h,.2,a,*sample(int(rng.integers(2,10))),rng))
    print(len(bounds),'Gram tests, 432 pairs of Alice axes, 864 independently optimized Bob observables')
    print('largest sum of two Gram eigenvalues in these tests %.11g'%max(bounds))

if __name__=='__main__':main()
