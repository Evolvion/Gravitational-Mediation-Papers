#!/usr/bin/env python3
"""Independent checks for Paper III. Python standard library plus NumPy.

The residual bound is rational. The remaining checks are diagnostics. They import
neither manuscript code nor the Causal-Diamonds implementation or data.
"""
import os
for key in ("VECLIB_MAXIMUM_THREADS","OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key] = "1"
from fractions import Fraction as R
from math import comb, exp, factorial, log, pi, sqrt
from itertools import product
import numpy as np


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]


def scale(a,d):
    return [c*d for c in a]


def dot(a,b):
    return sum(c*d*R(2,i+j+1) for i,c in enumerate(a) for j,d in enumerate(b)
               if c and d and (i+j)%2==0)


def prim(a):
    return [R(0)]+[c*R(1,i+1) for i,c in enumerate(a)]


def wavefront():
    # Build T=P P* directly in the power basis, with the exterior Dirichlet form.
    # No tridiagonal matrix, pivots, stated eigenvector or manuscript imports.
    top = 24
    leg = [[R(1)],[R(0),R(1)]]
    for j in range(1,top+2):
        leg.append(add([0]+scale(leg[-1],R(2*j+1,j+1)),scale(leg[-2],R(-j,j+1))))
    def apply(u):
        v = prim(u)
        y = add(scale(u,R(1,4)),[0,0]+scale(u,R(-1,4)))
        for j in range(1,len(v)):
            # l>=1 makes the constant term of v irrelevant.
            coeff = R(2*j+1,2)*dot(v,leg[j])
            f = prim(leg[j])
            y = add(y,scale(add([sum(f)],scale(f,-1)),coeff*R(j+1,2)))
        return y
    u = [R(1)]
    for _ in range(40):
        y = apply(u)
        if len(y)>top+1:
            y = add(y,scale(leg[top+2],-y[-1]/leg[top+2][-1]))[:top+1]
        u = [R(round(t/y[0]*10**22),10**22) for t in y]
    y = apply(u)
    norm = dot(u,u)
    low = dot(u,y)/norm
    variance = dot(y,y)/norm-low**2
    require(low>R(1,2) and variance>=0, "residual")
    high = low+variance/(low-R(1,2))
    require(R(".63617486527514")<low<=high<R(".63617486527515"), "scalar coefficient")
    print(f"Rational polynomial residual: C={float(low):.15f} (rounded), "
          f"enclosure width {float(high-low):.3g}")


def records():
    # Density-matrix multipliers by Gauss-Hermite integration, including self feedback.
    x,w = np.polynomial.hermite.hermgauss(28)
    rows = np.array(list(product(np.sqrt(2)*x,repeat=2)))
    weights = np.outer(w,w).ravel()/pi
    z = np.array(list(product([-1.,1.],repeat=2)))
    largest=0.
    for a,b,t in ((.6,-.9,.13),(1.2,.8,-.4),(.85,.35,.17)):
        s = np.diag([a,b])
        f = np.array([[.23,t/a],[t/b,-.34]])
        means = s@z.T
        k = np.exp(rows@means/2-(means**2).sum(axis=0)/4-1j*rows@f@z.T)
        actual = k.T@(weights[:,None]*k.conj())
        g = s.T@s+4*f.T@f
        d = z[:,None,:]-z[None,:,:]
        prodz = np.prod(z,axis=1)
        expected = np.exp(-np.sum((d@g)*d,axis=2)/8-1j*t*(prodz[:,None]-prodz))
        largest=max(largest,float(abs(actual-expected).max()))
    require(largest<1e-12, "record kernel")
    # Same instrument after rotating two simultaneous same-site records.
    s = np.array([[1.,0.],[1.,0.]])
    f = np.array([[0.,1.],[0.,-1.]])
    rot = np.array([[1.,1.],[1.,-1.]])/sqrt(2)
    costs=[]
    for o in (np.eye(2),rot):
        u,v=o@s,o@f
        costs.append(2*abs(u[:,0]*v[:,1]-u[:,1]*v[:,0]).sum())
        require(np.allclose(u.T@u+4*v.T@v,np.diag([2.,8.])), "record covariance")
        require(np.allclose(v.T@u,0), "vanishing response")
    require(np.allclose(costs,[4,0]),"basis-dependent cost")
    # Orthogonal re-labelling maximizes the absolute sum within each group.
    rng=np.random.default_rng(43526)
    for k in range(300):
        u,v=rng.normal(size=7),rng.normal(size=7)
        a,b=u/np.linalg.norm(u),v/np.linalg.norm(v)
        q,_=np.linalg.qr(np.column_stack([a+b,a-b]),mode="complete")
        cost=abs((q.T@u)*(q.T@v)).sum()
        require(abs(cost-np.linalg.norm(u)*np.linalg.norm(v))<1e-12,"rotated maximum")
    print(f"Gaussian quadrature error {largest:.3g}, same-record lower bounds 4 and 0, "
          "300 rotation maxima")


def mesh(edges, n):
    t,w=np.polynomial.legendre.leggauss(n)
    a,b=np.array(edges[:-1])[:,None],np.array(edges[1:])[:,None]
    return ((a+b+(b-a)*t)/2).ravel(), ((b-a)*w/2).ravel()


def largest_squared(B,seed):
    v=seed/np.linalg.norm(seed)
    for j in range(140):
        z=B.conj().T@(B@v)
        value=np.vdot(v,z).real
        if np.linalg.norm(z-value*v)<5e-14*value:
            return value,v
        v=z/np.linalg.norm(z)
    raise ArithmeticError("singular residual")


def raw_axis(xi,lam,n):
    # Direct Laplace transform of the image-interval kernel 120/(xi-t+t')^6.
    # The clock integral is evaluated on the real axis. No hypergeometric
    # reduction, polynomial columns, moment matrix, or Cauchy weights enter.
    delta=1/(1+np.exp(pi*lam))
    p,wp=mesh(np.linspace(-21.,lam+23.,28),n)
    z,wz=mesh([0.,3.,7.,16.,32.,64.,128.,256.,512.,1024.,1536.],n+4)
    poly=p*(p*p+4)*(p*p+16)
    d=poly/np.expm1(pi*p)*(1-delta+delta*np.exp(pi*p))
    y=np.arange(-9.,9.,1/(2*n))
    f=np.cosh(y)**(-6)*np.exp(z[:,None]/xi*(np.tanh(y)-1))
    transform=(f@np.exp(1j*np.outer(y,p)))/(2*n)
    kernel=(np.sqrt(wz*z**5*np.exp(-z*(1-2/xi)))[:,None]*
            transform*np.sqrt(wp/d)/(2*pi*xi**3))
    mu,v=largest_squared(kernel,kernel[0].conj())
    slope=mu*pi*np.sum(abs(v)**2*(1/(1+np.exp(pi*(lam-p)))-delta))
    return mu,slope


def continuous_columns(xi,lam,n):
    # Integrate the continuum frequency columns *before* evaluating their Gram
    # moments. The pole-residue reduction to the manuscript matrix is bypassed.
    p,wp=mesh(np.linspace(-24.,lam+35.,40),n)
    delta=1/(1+np.exp(pi*lam))
    W=p*(p*p+4)*(p*p+16)/(-np.expm1(-pi*p))/(1-delta+delta*np.exp(pi*p))
    series=[np.sqrt(wp*W/(120*xi**6))]
    for j in range(520 if xi<2.5 else 85):
        term=series[-1]*(6+2*j+1j*p)/(xi*sqrt((j+1)*(j+6)))
        series.append(term)
    require(np.vdot(term,term).real<1e-19, "last column")
    B=np.array(series)
    mu,v=largest_squared(B,B[0].conj())
    slope=mu*pi*np.sum(abs(v)**2*(1/(1+np.exp(pi*(lam-p)))-delta))
    return mu,slope


def crossings():
    rows=((2.1,2.4376400774,1.250e-3,4.7146e-4),(3,6.2496154923,1.218e-8,2.9728e-9),
          (5,12.1963620598,1.571e-16,2.2886e-17),(8,20.3800299175,1.714e-27,1.5630e-28),
          (12,31.0171379107,7.884e-42,4.7967e-43))
    for xi,lo,mb,gb in rows:
        center=lo+5e-11
        mu,slope=continuous_columns(xi,center,26)
        lam=center+(1-mu)/slope
        require(lo<lam<lo+1e-10,"continuum crossing")
        refined=continuous_columns(xi,lam,32)
        require(abs(refined[0]-1)<2e-12,"refined crossing")
        d=1/(1+exp(pi*lam))
        m=pi*d*(1-d)/refined[1]
        gap=d/(1-d)**2/(1+2*m-d)-7.5*m**3
        require(d<m<mb and gap>gb,"matching moment")
        print(f"xi={xi:4g}  lam={lam:.12f}  delta={d:.8g}  m={m:.8g}  gap>={gap:.8g} (diagnostic)")
        if xi<4:
            mu_raw,slope_raw=raw_axis(xi,lam,28)
            coarser=raw_axis(xi,lam,20)
            err=max(abs(mu_raw-1),abs(slope_raw-refined[1]))
            require(err<5e-10 and abs(coarser[0]-mu_raw)<1e-8, "pre-reduction transform")
            print(f"  direct time/gamma transform, maximum level/slope difference {err:.3g}")


def gravity_and_charge():
    # Plane-wave conservation for the proposed compact source, and independent
    # quadratures of its three azimuthal polarization laws.
    mu,w=np.polynomial.legendre.leggauss(30)
    ph=2*pi*np.arange(20)/20
    x=np.outer(np.sqrt(1-mu**2),np.cos(ph))
    y=np.outer(np.sqrt(1-mu**2),np.sin(ph))
    z=np.broadcast_to(mu[:,None],x.shape)
    n=np.stack((x,y,z),axis=-1)
    directions=[np.diag([1.,-1.,0.]),np.array([[0.,0.,1.],[0.,0.,0.],[1.,0.,0.]]),
                np.diag([1.,1.,-2.])/sqrt(3)]
    densities=np.array([5/32*(1+6*mu**2+mu**4),5/8*(1-mu**4),15/16*(1-mu**2)**2])
    e=[densities[1],densities[0]-1.5*densities[1]+1.5*densities[2],
       3*densities[1]-2*densities[2]]
    for r,D in enumerate(directions):
        dn=n@D
        val=(dn*n).sum(axis=-1)
        p=((dn**2).sum(axis=-1)-val**2).mean(axis=-1)
        ptt=np.eye(3)-n[...,None,:]*n[...,:,None]
        proj=ptt@D@ptt+val[...,None,None]/2*ptt
        g=(proj**2).sum(axis=(-1,-2)).mean(axis=-1)
        require(abs(p@w-.8)<1e-12 and abs(g@w-1.6)<1e-12,"angle normalization")
        require(np.max(abs(p/.8-e[r]))<1e-12 and np.max(abs(g/1.6-densities[r]))<1e-12,
                "angular identities")
        for omega,k in ((.33,np.array([1.,2.,3.])),(-1.,np.array([.4,.1,.3]))):
            # Frequency convention exp(i k.x - i omega t). Omit a common factor.
            S=np.vstack([k,omega*np.eye(3)])
            T=S@D@S.T
            require(np.max(abs(np.r_[-omega,k]@T))<1e-13,"stress conservation")
    # Integrate the unsmoothed inertial cross kernel on smooth rapidity grids.
    y=np.arange(-7.,7.,1/32)
    q=4.7
    h=np.exp(1j*q*y)/np.cosh(y)**8/32
    s=(np.tanh(y)[:,None]-np.tanh(y)[None,:])/2.1
    functions=[(1+6*s*s+s**4)/(1-s*s)**5,-(1+s*s)/(1-s*s)**4,1/(1-s*s)**3]
    cross=[120/2.1**6*(h@f@h) for f in functions]
    expected=[.21361122294459775,-.10497818892110354,.08201205319375991]
    require(max(abs(a-b) for a,b in zip(cross,expected))<2e-12,"time-domain cross kernels")
    p,wp=mesh(np.linspace(-21.,25.,32),24)
    d=p*(p*p+4)*(p*p+16)/np.expm1(pi*p)
    a=lambda t: pi*(t-q)/np.sinh(pi*(t-q)/2)
    P,Q,l=[np.sum(wp*d*f) for f in (a(p)**2,a(-p)**2,a(p)*a(-p))]
    require(abs(P-.13462421482808667)<1e-11 and abs(Q-48427.64594045956)<1e-7
            and abs(l-.8112638271762239)<1e-9, "time-profile Fourier tests")
    print(f"Stress and polarization checks passed. Direct point pulses "
          f"P={P:.8g}, Q={Q:.8g}, l={l:.8g}, M={np.round(np.real(cross),8)}")


def tmsv_fidelity(delta,n,x,cut=22):
    # Undo squeezing after the field is discarded. Every controlled field ket
    # becomes two product coherent states, with transformed displacements.
    z=delta/(1-delta)
    c=1/sqrt(1-z*z)
    s=z*c
    u=-1j*sqrt(x)*np.exp(-2j*pi*np.arange(n)/n)
    alpha=c*u[:,None]-s*u.conj()[None,:]
    beta=alpha.T
    def coeff(a):
        seq=[np.exp(-abs(a)**2/2)]
        for k in range(1,cut):
            seq.append(seq[-1]*a/sqrt(k))
        return np.array(seq)
    states=coeff(alpha)[:,None,:,:]*coeff(beta)[None,:,:,:]
    # Avoid subtracting the vacuum constant between Fourier samples when
    # the target Bell excess is far below an individual matrix entry.
    states[0,0]=np.expm1(-(abs(alpha)**2+abs(beta)**2)/2)
    f=np.fft.fft2(states,axes=(-2,-1))/n**2
    f[0,0,0,0]+=1
    pop=(abs(f)**2).sum(axis=(0,1))
    require(abs(pop.sum()-1)<1e-12,"coherent norm")
    coherence=-np.vdot(f[:,:,0,0],f[:,:,1,1]).real
    local=coherence-(pop[1,:].sum()+pop[:,1].sum()-2*pop[1,1])/2
    common=coherence-(pop[0,1]+pop[1,0])/2
    return local,common,pop[:2,:2].sum()


def gaussian():
    for d in (1e-3,1e-5,1e-7):
        ratios=[]
        for n in (3,4,5):
            x=(factorial(n-2)*d)**(1/(n-2))
            local=tmsv_fidelity(d,n,x)[0]
            ratio=local/(x*d*(n-2)/(n-1))
            require(local>0 and abs(1-ratio)<.4,"fixed branch scaling")
            ratios.append(ratio)
        _,common,success=tmsv_fidelity(d,16,.5)
        ratio=common/(d/(2*np.e))
        require(abs(success-1/np.e)<.005 and abs(ratio-1)<.01,"common flag")
        print(f"TMSV d={d:g} local N=3,4,5 ratios {np.round(ratios,6)}, flag ratio {ratio:.7g}")
    # Exact low-count probabilities from the number generating determinant,
    # for symmetric matched covariances. Test both quadrature phases of l.
    J=np.array([[0.,1.],[-1.,0.]])
    O=np.kron(np.eye(2),J)
    T=np.diag([1.,1.,1.,-1.])
    Z=np.diag([1.,-1.])
    count=0
    for d,p,f,angle in product((.0005,.01,.06),(.005,.04,.2),(.0,.3,.85),(.3,1.2)):
        l=f*p*np.exp(1j*angle)
        L=np.array([[l.real,l.imag],[l.imag,-l.real]])
        A=(p+.5)*np.eye(2)+L
        C=(p+d)*np.eye(2)+L
        V=T@np.block([[A,C],[C,A]])@T
        if np.linalg.eigvalsh(V+.5j*O)[0]<-1e-13:
            continue
        def number_terms(V):
            U=V+.5*np.eye(len(V))
            prob=1/sqrt(np.linalg.det(U))
            return prob,np.eye(len(V))-np.linalg.inv(U)
        vac,H=number_terms(V)
        single,Hs=number_terms(A)
        pa=single*Hs.trace()/2
        u,v=H[:2,:2].trace()/2,H[2:,2:].trace()/2
        pab=vac*(u*v+.5*np.linalg.norm(H[:2,2:])**2)
        p01=vac*v
        coherence=vac*np.trace(H[:2,2:]@Z)/2
        bell=coherence-pa+pab
        b=pa-p01-pab
        predicted=d/((1-d)**2*sqrt((1+2*p+d)**2-4*abs(l)**2))-b
        require(abs(bell-predicted)<2e-13 and -1e-13<=b<=7.5*(p+d)**3,"number witness")
        count+=1
    print(f"Photon-generating-function checks {count}")


if __name__=="__main__":
    wavefront()
    records()
    crossings()
    gravity_and_charge()
    gaussian()
    print("Independent Paper III checks passed.")
