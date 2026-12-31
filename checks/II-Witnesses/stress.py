"""Finite-dimensional cross-checks for Paper II, separate from the proofs.

Requires NumPy. Uses public, fixed pseudorandom inputs and no files.
The entrywise map is derived directly from the signed branch energies.
"""
from math import sin, cos, exp, sqrt, cosh, sinh, atanh
import numpy as np

I, X, Y, Z = np.eye(2), np.array([[0,1],[1,0]]), np.array([[0,-1j],[1j,0]]), np.diag([1,-1])
paulis = (I,X,Y,Z)
products = np.array([[np.kron(a,b) for b in paulis] for a in paulis])
branches = np.array([[1,1],[1,-1],[-1,1],[-1,-1]],dtype=float)
energies = branches.prod(1)
diff = branches[:,None,:]-branches[None,:,:]
mask = np.count_nonzero(diff,axis=-1) <= 1
rng = np.random.default_rng(3122907)
peak = .7474624279878782
filtered_peak = .52921436720686


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def close(x,y,tol=2e-10):
    d=np.max(np.abs(np.asarray(x)-np.asarray(y)))
    check(d<=tol, f"{x!r} differs from {y!r} by {d}")


def channel(A,B,c,d):
    tGamma=2*np.array([[A,d],[d,B]])
    decay=np.einsum('ija,ab,ijb->ij',diff,tGamma,diff)/8
    phase=(c/2)*(energies[:,None]-energies[None,:])
    return np.exp(-decay + 1j*phase)


def moments(rho):
    return np.einsum('abij,ji->ab',products,rho).real


def N(rho):
    pt=rho.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)
    return -np.minimum(np.linalg.eigvalsh(pt),0).sum()


def beta(rho):
    t=moments(rho)[1:,1:]
    return 2*np.linalg.norm(np.linalg.svd(t,compute_uv=False)[:2])


def apply(rho,A,B):
    k=np.kron(A,B)
    state=k@rho@k.conj().T
    return state/state.trace(),state.trace().real


def state():
    psi=rng.normal(size=2)+1j*rng.normal(size=2)
    return np.outer(psi,psi.conj())/np.vdot(psi,psi)


def balanced(c):
    b=exp(-2*c)
    r=(1-b*b)/2
    R=sqrt(r*r+4*b*sin(c)**2)
    P=sqrt(R*R+2*(1-b)**2)
    return (R-r)/4, (R-r)/(2*(P+r)) if c else 0.


def filter_normal(rho):
    t=moments(rho)
    p,q,s=t[1,0],t[0,1],t[1,1]
    add=-atanh((p+q)/(1+s))
    sub=-atanh((p-q)/(1-s))
    def boost(v):
        return exp(-abs(v)/2)*(I*cosh(v/2)+X*sinh(v/2))
    return apply(rho,boost((add+sub)/2),boost((add-sub)/2))


def simulation(A,B,c):
    """Build the LOCC map from the actual diagonal Kraus operators."""
    p=exp(-A)*cos(c)
    q=exp(-B)*cos(c)
    a=sqrt(max(0.,1-p*p))
    b=sqrt(max(0.,1-q*q))
    m=abs(sin(c))
    w1,w2=(m*exp(-A)/(a*b),m*exp(-B)/(a*b)) if a*b else (0.,0.)
    check(w1+w2<1+1e-10,"simulation probabilities")
    # Independent random phases I or Z for the residual weight.
    mult=(1-w1-w2)*np.kron(I+p*X,I+q*X).astype(complex)
    def unit(y0):
        return np.array([1.,y0])
    def ket(x0,z0):
        if z0>=0:
            t=sqrt((1+z0)/2)
            return np.array([t,x0/(2*t)])
        t=sqrt((1-z0)/2)
        return np.array([x0/(2*t),t])
    for eps in [1,-1]:
        k1=np.kron(unit(p+1j*eps*a),ket(q,-eps*np.sign(sin(c))*b))
        k2=np.kron(ket(p,-eps*np.sign(sin(c))*a),unit(q+1j*eps*b))
        mult+=w1*np.outer(k1,k1.conj())+w2*np.outer(k2,k2.conj())
    return mult


def test_point(A,B,c,d):
    coeff=channel(A,B,c,d)
    eq=coeff/4
    x,y=exp(-A),exp(-B)
    s,r=x*y*cosh(2*d),x*y*sinh(2*d)
    p,q=x*cos(c),y*cos(c)
    close(moments(eq),[[1,q,0,0],[p,s,0,0],[0,0,r,-x*sin(c)],[0,0,-y*sin(c),0]])
    check(np.linalg.eigvalsh(eq).min()>-1e-12,"positivity")
    close(simulation(A,B,c)[mask],coeff[mask])
    P2=(1+s)**2-(p+q)**2
    Q2=(1-s)**2-(p-q)**2
    R2=r*r+(x+y)**2*sin(c)**2
    P,Q,R=(sqrt(max(0,t)) for t in (P2,Q2,R2))
    T0=r*r+(x*x+y*y)*sin(c)**2
    check(P*Q>=T0-1e-10,"normal form bound")
    nmax=max(0,R-Q)/4
    fmax=max(0,R-Q)/(2*(P+Q)) if P+Q else 0.
    m=(A+B)/2
    check(nmax<=balanced(c)[0]+1e-10,"raw bound")
    check(fmax<=(balanced(m)[1] if m<=1.4 else .09)+1e-10,"heralded bound")
    if c and A+B>1e-5:
        nf,success=filter_normal(eq)
        close(N(nf),fmax,1e-8)
        close(moments(nf)[0,1:],0,1e-8)
        close(moments(nf)[1:,0],0,1e-8)
        check(np.linalg.norm(moments(nf)[1:,1:])<=1+1e-9,"filtered spin norm")
    product=np.kron(state(),state())
    rho=product*coeff
    check(N(rho)<=nmax+1e-9,"unequal preparation")
    F,G = rng.normal(size=(2,2,2))+1j*rng.normal(size=(2,2,2))
    out,_=apply(rho,F,G)
    check(N(out)<=fmax+1e-9,"random filtering")
    check(np.linalg.norm(moments(out)[1:,1:])<=1+1e-9,"random filtered spin norm")


def test_three():
    rho=channel(peak,peak,peak,peak)/4
    close(N(rho),.0812896480701522)
    close(beta(rho),1.65178593293492)
    t=moments(rho)[1:,1:]
    _,vec=np.linalg.eigh(t[1:,1:])
    # Common rotations align the two positive eigenvalues to x,y.
    angle=np.arctan2(*vec[::-1,1])
    u=cos(angle/2)*I+1j*sin(angle/2)*X
    rotated,_=apply(rho,u,u)
    twirled=sum(apply(rotated,w,w)[0] for w in paulis)/4
    # In this frame the occupied maximum is Psi+, the absent state Psi-.
    raw,_=apply(twirled,I,X)
    close(np.trace(raw@products[3,3]).real,2*N(rho))
    r=np.kron(raw,np.kron(raw,raw))
    # Basis indices (a1,b1,a2,b2,a3,b3). Bilateral CNOT flips each target.
    perm=np.arange(64)
    perm=perm ^ ((perm>>4)<<2) ^ (perm>>4)
    r=r[perm][:,perm].reshape(4,16,4,16)
    success=sum(r[:,j,:,j] for j in (0,3,12,15))
    prob=success.trace().real
    score=np.sqrt(2)*np.trace(success@(products[1,1]-products[2,2])).real/prob
    close(prob,.2698240206503)
    close(score,2.0589326977965)
    print(f"three-copy gate simulation success {prob:.12f}, CHSH {score:.12f}")


def test_asymmetric():
    """Direct raw two-path by three-path output and binary observables."""
    p, q = 1/6, 5/6
    e, v, u = np.array([1.,0,0]),np.array([0.,1,1])/sqrt(2),np.array([0.,1,-1])/sqrt(2)
    xp, zp = np.outer(e,v)+np.outer(v,e), np.outer(e,e)-np.outer(v,v)
    b0, b1 = [(-zp+sign*xp)/sqrt(2)-np.outer(u,u) for sign in [1,-1]]
    close(b0@b0,np.eye(3))
    close(b1@b1,np.eye(3))
    bell = np.kron(Z,b0+b1)+np.kron(X,b0-b1)
    initial = np.kron(np.sqrt([p,q]),np.sqrt([p,q/2,q/2]))
    values = []
    for C in (1,1.25,2,4,10):
        for j in (int(40*C),int(53*C),int(100*C)):
            for skip in [1, .9, .25, 0]:
                k = 1-skip/(25*C*j)
                L = sqrt(j*np.pi/k)
                d = L/j
                xy = np.array([(a,b) for a in [0,L] for b in [0,L+d/2,L-d/2]])
                delta = xy[:,None,:]-xy[None,:,:]
                gram = np.array([[1,k],[k,1]])
                power = np.einsum('ija,ab,ijb->ij',delta,gram,delta)
                psi = initial*np.exp(1j*k*xy.prod(1))
                rho = np.outer(psi,psi.conj())*np.exp(-.5*C*power)
                close(rho.trace(),1)
                check(np.linalg.eigvalsh(rho).min()>-1e-11,"qutrit positivity")
                value = np.trace(bell@rho).real
                a = q*(1-exp(-C*d*d/2))/2
                t = 2*p*q*exp(-C*((1-k)*L*L+d*d/8))*cosh(C*(1-k)*L*d/2)
                close(value,2*(q*q-a+(2*p*q-p*p-a+t)/sqrt(2)))
                check(value>2.03057,"raw two by three CHSH")
                values.append(value)
    close(values[0],2.03062307307018)
    print(f"{len(values)} direct two by three tests, C=1, j=40, k=.999 gives {values[0]:.12f}")


def main():
    test_asymmetric()
    test_three()
    f,success=filter_normal(channel(filtered_peak,filtered_peak,filtered_peak,filtered_peak)/4)
    close(success,.372575165612)
    close(N(f),.092398804173617)
    for c in [0,.001,.1,.2,filtered_peak,peak,1.,1.4,1.5,np.pi,5.]:
        for d in [0,c,-c]:
            test_point(c,c,c,d)
    test_point(.4,.1,.2,.2)
    for _ in range(500):
        z=10**rng.uniform(-2.2,.7)
        u=rng.uniform(-2.2,2.2)
        phase=z*rng.choice([1.,rng.random()])
        d=z*rng.choice([-1.,1.,rng.uniform(-1,1)])
        test_point(z*exp(u),z*exp(-u),phase,d)
    print("534 fixed and seeded channel, LOCC and filter comparisons passed")


if __name__=="__main__":
    main()
