#!/usr/bin/env python3
"""Compare the full 4 x 4 Schur multipliers, including both double flips.
Check the rank-one exposed family, its precision penalty, the channel distance
and two conditional local measurements. NumPy only. These are diagnostics.
"""
from check import (np,math,I,X,Y,Z,H,pp,par,labels,obs,rho,mom,score,norm,
                   check,classify,realize,rectangle)
from itertools import product

XX=np.kron(X,X)
YY=np.kron(Y,Y)
def pair(z):
    return float((z.conj()@XX@z).real),float((z.conj()@YY@z).real)

def test_identities():
    rng=np.random.default_rng(907)
    for it in range(1200):
        z=rng.normal(size=4)+1j*rng.normal(size=4)
        if it%2:
            for ii in [[0,3],[1,2]]:
                z[ii]/=math.sqrt(2)*norm(z[ii])
        z/=norm(z)
        p,r,s,q=mom(rho(z))[:4]
        w,v=pair(z)
        e=sum(abs(z[[0,3]])**2)
        check(p*q+r*s-w,(2*e-1)*v)
        if it%2:
            check(w,p*q+r*s)
            check(v*v,1+w*w-(p*p+r*r+s*s+q*q))
    print('1,200 pure double-flip identities, including 600 balanced cases')

def diffusion(x,y,c,f=0.):
    """x,y single-lab visibility. f is T times the correlated rate."""
    phase=np.exp(1j*par*c/2)
    a,b=labels.T
    da=np.subtract.outer(a,a)/2
    db=np.subtract.outer(b,b)/2
    return rho(phase)*x**(da**2)*y**(db**2)*np.exp(-f*da*db)

def complete(arr,pos):
    z=realize(arr,pos)[0].copy()
    E=sum(abs(z[[0,3]])**2)
    O=sum(abs(z[[1,2]])**2)
    if E*O==0:
        assert norm(arr)<1e-13
        return np.eye(4,dtype=complex)
    z[[0,3]]/=math.sqrt(2*E)
    z[[1,2]]/=math.sqrt(2*O)
    g=2*math.sqrt(E*O)
    high=(1+min(g,1.))/2
    ops=[]
    for i,j in product(range(2),repeat=2):
        v=np.kron([I,X][i],[I,X][j])@(z if i==j else z.conj())
        for a,b in product(range(2),repeat=2):
            wt=[high,1-high][a]*[high,1-high][b]
            ops.append(math.sqrt(wt)*np.kron([I,Z][a],[I,Z][b])@v)
    return np.array(ops)

def instantiate(K,pos=False):
    check(np.sum(abs(K)**2,axis=0),1)
    phases=np.array([rectangle(k) for k in K])
    check(phases.imag,0)
    if pos:assert min(phases.real)>-1e-12
    return K.T@K.conj()

def independent():
    rng=np.random.default_rng(125)
    points=[(1,1,0),(0,0,1.1),(1,1,math.pi/2),(.96,.28,math.pi/4),(1,0,1.2)]
    for i in range(800):
        a,b=rng.uniform(.05,1.,2)
        c=rng.uniform(-np.pi,np.pi)
        D=np.abs([[a*math.cos(c),a*math.sin(c)],[b*math.sin(c),b*math.cos(c)]])
        scale=norm(D) if i%2==0 and np.linalg.det(D)<0 else norm(D,2)
        gain=(1. if i%3==0 else rng.uniform(.05,1.))/scale
        points.append((a*gain,b*gain,c))
    errs=[]
    for x,y,c in points:
        arr=np.array([x*np.cos(c),-x*np.sin(c),-y*np.sin(c),y*np.cos(c)])
        target=diffusion(x,y,c)
        for pos in [True,False]:
            if classify(arr)[1 if pos else 2]:
                K=complete(arr,pos)
                errs.append(check(instantiate(K,pos),target,5e-11))
    print(len(errs),'independent dephasing channel constructions, max multiplier residual %.3g'%max(errs))

def boundary_z(x,y,t):
    # Use one vector on the exposed boundary, with equal even/odd mass.
    S=np.array([[x+t*y,x-t*y],[y-t*x,y+t*x]])/math.sqrt(2)
    S[abs(S)<1e-15]=0.
    D=S*np.array([[1.,-1.],[-1.,1.]])
    z=realize(D.ravel(),t>=0)[0].copy()
    for ij in [[0,3],[1,2]]:
        z[ij]/=math.sqrt(2)*norm(z[ij])
    check(mom(rho(z))[:4],D.ravel())
    w,v=pair(z)
    check(w,x*y*(1+t*t))
    check(v*v,w*w-t*t)
    # Choose the sign of YY by swapping the two parity classes.
    if v<0:z=np.kron(X,I)@z.conj()
    return z

def correlated(x,y,s,v):
    # Compose the two slope signs and two YY signs, then flip both bits.
    h=math.sqrt(max(0.,(x*x-y*y*s)*(y*y-x*x*s)))
    r=(1+v/h)/2 if h>1e-14 else .5
    assert -1e-12<=r<=1+1e-12
    ops=[]
    for t in (math.sqrt(s),-math.sqrt(s)):
        z=boundary_z(x,y,t)
        for wt,m in [(r,z),(1-r,np.kron(X,I)@z.conj())]:
            for n in (m,XX@m):
                ops.append(math.sqrt(max(0.,wt))*n)
    return instantiate(np.asarray(ops),s==0)

def test_correlated():
    rng=np.random.default_rng(8484)
    errs=[]
    for n in range(301):
        y=rng.uniform(.08,1/math.sqrt(2)) if n else 1/math.sqrt(2)
        x=math.sqrt(1-y*y)
        s=(y/x)**2*[0.,1.,rng.uniform()][n%3]
        v=(0. if n%3==1 else
           math.sqrt(max(0.,(x*x-y*y*s)*(y*y-x*x*s)))*rng.uniform(-1,1))
        w=x*y*(1+s)
        M=diffusion(x,y,np.pi/4)
        M[0,3]=M[3,0]=w-v
        M[1,2]=M[2,1]=w+v
        errs.append(check(correlated(x,y,s,v),M))
        f=math.acosh(1+(x*y)**2)*rng.uniform(-1.,1.)
        assert f*f<=4*math.log(x)*math.log(y)+1e-14
        s=math.cosh(f)-1
        errs.append(check(correlated(x,y,s,x*y*math.sinh(f)),diffusion(x,y,np.pi/4,f)))
    print(len(errs),'real correlated boundary maps, max residual %.3g'%max(errs))
    x,y,f=.96,.28,.45
    M=diffusion(x,y,np.pi/4,f)
    assert np.linalg.eigvalsh(M)[0]>0
    a=mom(M/4)[:4]
    assert all(classify(a)[1:])
    check(a,[x/math.sqrt(2),-x/math.sqrt(2),-y/math.sqrt(2),y/math.sqrt(2)])
    h=(x*(a[0]-a[1])+y*(a[3]-a[2]))/math.sqrt(2)
    w=(XX@M).trace().real/4
    check(h,1.)
    assert w>y/x+.0048
    print('correlated counterexample, H, XX, margin over y/x, min eigenvalue',
          h,w,w-y/x,np.linalg.eigvalsh(M)[0])
    for _ in range(2000):
        z=rng.normal(size=4)*np.exp(1j*labels@rng.normal(size=2))
        z/=norm(z)
        p,r,s,q=mom(rho(z))[:4]
        h=(x*(p-r)+y*(q-s))/math.sqrt(2)
        assert h<=1+1e-14
        w=pair(z)[0]
        assert w<=y/x+(2+(1+y+y*y)/x)*math.sqrt(2*max(0.,1-h))+1e-14
    print('2,000 signed-vector precision penalties checked')

def test_distance():
    rng=np.random.default_rng(815)
    errs=[]
    def parity(z):
        return np.array([[1. if a==b else (z if a==1 else np.conj(z)) for b in par] for a in par])
    trnorm=lambda a:sum(abs(np.linalg.eigvalsh(a)))
    for i in range(220):
        b=rng.uniform(0.,np.pi/8)
        ang=rng.uniform(2*b,np.pi/2-2*b)
        z=np.exp(1j*ang)*(1 if i%2 else rng.uniform())
        u,v=np.real(z),np.imag(z)
        c,s=math.cos(2*b),math.sin(2*b)
        delta=max(0.,u+v-c-s)
        w=z-(1+1j)*delta/2
        # Construct the nearest point using the chord and the origin.
        wt=np.linalg.solve([[c,s],[s,c]],[w.real,w.imag])
        assert min(wt)>-1e-12 and sum(wt)<=1+1e-12
        G=wt[0]*parity(c+1j*s)+wt[1]*parity(s+1j*c)+(1-sum(wt))*parity(0)
        errs.append(check(G,parity(w)))
        diff=parity(z)-G
        d=delta/math.sqrt(2)
        check(trnorm(diff/4),d)
        check(score(diff/4),delta)
        for k in (1,2,4,7):
            a=rng.normal(size=4*k)+1j*rng.normal(size=4*k)
            a/=norm(a)
            out=np.kron(diff,np.ones((k,k)))*rho(a)
            assert trnorm(out)<=d+1e-12
    print('220 channel projections and 880 reference-state tests, max residual %.3g'%max(errs))

def test_readout():
    for err in (0.,.005,.05,.2):
        effect=0.*H
        for direction,z,flip in product((0,1),(1,-1),(0,1)):
            prob=.5*[1-err,err][flip]
            first=(I+z*Z)/2
            second=(I+(1-2*err)*(X-z*(-1)**flip*Y)/math.sqrt(2))/2
            factors=(first,second) if direction else (second,first)
            effect+=prob*np.kron(*factors)
        R=1-2*err
        check(effect,(np.eye(4)+(R*(obs[0]+obs[3])-R*R*(obs[1]+obs[2]))/math.sqrt(8))/2)
    print('Conditional readout POVM checked with four independent error rates')

if __name__=='__main__':
    test_identities()
    independent()
    test_correlated()
    test_distance()
    test_readout()
