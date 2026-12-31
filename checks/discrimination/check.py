#!/usr/bin/env python3
"""Independent matrix tests of the analytic claims. Requires NumPy, no downloads."""
import math
import numpy as np

I, X, Y, Z = (np.array(m, dtype=complex) for m in
              ([[1,0],[0,1]], [[0,1],[1,0]], [[0,-1j],[1j,0]], [[1,0],[0,-1]]))
obs = np.array([np.kron(a,b) for a,b in
                [(X,I),(Y,Z),(Z,Y),(I,X),(Y,I),(I,Y),(X,Z),(Z,X),(Z,I),(I,Z),(Z,Z)]])
H = (obs[0]+obs[3]-obs[1]-obs[2])/2
pp = np.ones(4, dtype=complex)/2
labels = np.array([[1,1],[1,-1],[-1,1],[-1,-1]])
par = labels.prod(axis=1)
rho = lambda v: np.outer(v,v.conj())
mom = lambda state: np.einsum('ijk,kj->i',obs,state).real
score = lambda state: np.trace(H @ state).real
norm = np.linalg.norm

def check(actual, expected, eps=3e-11):
    err = np.max(abs(np.asarray(actual)-np.asarray(expected)))
    assert err <= eps, (actual,expected,err)
    return err

def classify(arr):
    p,r,s,q = arr
    D = np.abs(np.reshape(arr,(2,2)))
    signed = norm(D,2)<=1+1e-12
    positive = signed and (np.linalg.det(D)>=-1e-12 or norm(D)<=1+1e-12)
    separable = (max(abs(p),abs(q))<=1+1e-12 and
                 (abs(r)+abs(s))**2 <= (1-p*p)*(1-q*q)+1e-12)
    return separable, positive, signed

def realize(arr, positive=False):
    """Produce all four Kraus vectors, including zero and sparse boundary data."""
    if not classify(arr)[1 if positive else 2]:
        raise ValueError("outside the requested region")
    D = np.abs(np.reshape(arr,(2,2)))
    f = norm(D)
    if f <= 1+1e-14:
        L = norm(D,axis=1)
        x = y = L[0]/f if f else 0.0
        Br = np.array([v/m if m else np.array([1.,0.]) for v,m in zip(D,L)])
        amp = f
    elif (D[:,0] @ D[:,1]) == 0: # weighted permutation
        amp = np.max(D)
        F = (D>0).astype(float)
        x,y = F[0]
        M = D/amp
        Br = M + (1.-F)*np.sqrt(np.maximum(0.,1.-M[:,::-1]**2))
    else:
        # The SVD of a near-permutation can return exact zeros in a
        # singular vector. Use the positive eigenvector without cancellation.
        G=D.T@D
        g=(G[0,0]-G[1,1])/2
        h=math.hypot(g,G[0,1])
        b=np.array([h+g,G[0,1]]) if g>=0 else np.array([G[0,1],h-g])
        b=b/norm(b)
        a=D@b
        amp=norm(a)
        a=a/amp
        F = np.sqrt(D * a[:,None]/(amp*b[None,:]))
        x,y = F[0]
        Br = np.sqrt(D * b[None,:]/(amp*a[:,None]))
        check(np.sum(F**2,axis=0),1)
    check(np.sum(Br**2,axis=1),1)
    if positive:
        assert x+1e-12 >= y
    sign = np.where(np.reshape(arr,(2,2))<0,-1.,1.)
    B = Br*sign
    za = B[0,0]+1j*B[0,1]
    zb = B[1,1]+1j*B[1,0]
    # atan2 avoids a loss of precision at horizontal/vertical singular directions
    if f > 1+1e-14:
        sm,df = np.arctan2(F[0],F[1])
    else:
        sm = df = math.atan2(L[0],L[1])
    u,v = (sm-df)/2,(sm+df)/2
    even = math.sqrt((1+math.sqrt(max(0.,1-amp*amp)))/2)
    odd = amp/(2*even)
    z = np.array([even*math.cos(u),odd*math.cos(v)*zb,
                  odd*math.sin(v)*za,even*math.sin(u)*za*zb])
    return np.array([np.kron([I,X][i],[I,X][j]) @ (z if i==j else z.conj())
                     for i in [0,1] for j in [0,1]])

def rectangle(z):
    return z[0]*z[3]*np.conj(z[1]*z[2])

def check_reconstruction():
    rng = np.random.default_rng(411)
    errs = []
    fixed = [[0,0,0,0],[1,0,0,1],[0,1,1,0],[.6,-.4,-.4,.6],
             [0,.9,.83,0],[.3,.45,-.5,-.4],[.65,.3,0,-.8],
             [0,0,0,-1],[0,.8,0,.6],[-.65,0,-.43,.74]]
    assert classify(fixed[2])==(False,False,True)
    assert classify(fixed[3])==(False,True,True)
    for it in range(2400+len(fixed)):
        if it < len(fixed):
            arr = np.array(fixed[it])
        else:
            D = rng.uniform(-1,1,(2,2))
            if it%6==0:
                D.flat[it%4] = 0
            positive = it%3==0
            scale = norm(D) if positive and np.linalg.det(abs(D))<0 else norm(abs(D),2)
            arr = (D/scale).ravel()*(1. if it%2==0 else rng.uniform())
        for pos in [False,True]:
            if not classify(arr)[1 if pos else 2]:
                continue
            K = realize(arr,pos)
            rect = np.array([rectangle(k) for k in K])
            check(rect.imag,0)
            if pos:
                assert rect.real.min()>=-1e-12
            check(np.sum(abs(K)**2,axis=0),1)
            outcomes = [rho(k*pp) for k in K]
            for state in outcomes:
                check(mom(4*state)[:4],arr)
            errs.append(check(mom(sum(outcomes)),np.r_[arr,np.zeros(7)]))
    print("Reconstruction of",len(errs),"instruments, max absolute moment residual %.2g" % max(errs))

def check_identities():
    rng = np.random.default_rng(199)
    check(np.linalg.eigvalsh(H),[-math.sqrt(2),0,0,math.sqrt(2)])
    for _ in range(1500):
        z = rng.normal(size=4)+1j*rng.normal(size=4)
        z /= norm(z)
        assert score(rho(z))**2 <= 1+16*rectangle(z).imag+1e-12
        z = rng.normal(size=4)*np.exp(1j*labels@rng.normal(size=2))
        z /= norm(z)
        k = rng.uniform()
        a = rng.normal(size=4)*np.exp(1j*labels@rng.normal(size=2))
        a /= norm(a)
        assert classify(mom(k*rho(z)+(1-k)*rho(a))[:4])[2]
        a = np.abs(a)*np.exp(1j*labels@rng.normal(size=2))
        z = np.abs(z)*np.exp(1j*labels@rng.normal(size=2))
        assert classify(mom(k*rho(z)+(1-k)*rho(a))[:4])[1]
        b = rng.uniform(0,.5)
        z *= np.exp(1j*par*rng.uniform(-b,b))
        assert abs(score(rho(z)))<=math.sqrt(1+math.sin(min(4*b,math.pi/2)))+1e-12
    print("1,500 generic pure vectors, signed and positive mixtures, and phase budgets checked")

def check_diffusion():
    rng = np.random.default_rng(180)
    errs = []
    for i in range(500):
        a,b = rng.uniform(.01,5,size=2)
        ab = (1. if i%5==0 else rng.uniform(-1,1))*math.sqrt(a*b)
        w = (1. if i%2==0 else rng.uniform(-1,1))*math.sqrt(a*b)/4
        T = rng.uniform(0,4)
        g = T*np.array([[a,ab],[ab,b]])
        S = -T*w*np.array([[ab/b,1],[1,ab/a]])
        R = []
        for sign in [1,-1]:
            e,Q = np.linalg.eigh(g+sign*4*S)
            assert e[0] > -1e-12
            R.append(np.diag(np.sqrt(np.maximum(0,e))) @ Q.T)
        U = np.vstack(R)/2
        V = np.vstack([R[0],-R[1]]).T/4
        gram = np.empty((4,4),complex)
        target = np.empty_like(gram)
        for j,x in enumerate(labels):
            for k,y in enumerate(labels):
                dx,dy = U@x-U@y, (x-y)@V
                center = U@(x+y)/2
                gram[j,k] = np.exp(-dx@dx/8-dy@dy/2+1j*dy@center)
                target[j,k] = np.exp(-(x-y)@g@(x-y)/8-1j*T*w*(par[j]-par[k]))
        errs.append(check(gram,target))
        assert classify(mom(gram/4)[:4])[1]
    print("500 Gaussian completions, full-channel residual %.2g" % max(errs))

def twirl(ops):
    check(sum(k.conj().T@k for k in ops),np.eye(4))
    masks = [np.kron(a,b) for a in [I,Z] for b in [I,Z]]
    avg = sum(rho(u@k@u@pp) for u in masks for k in ops)/4
    fs = [np.bitwise_xor.outer(np.arange(4),np.arange(4))==i for i in range(4)]
    sectors = [sum(rho((k*f)@pp) for k in ops) for f in fs]
    check(avg,sum(sectors))
    leak = sum(norm(k-np.diag(np.diag(k)))**2 for k in ops)/4
    check(leak,1-np.trace(sectors[0]))
    return score(avg),leak

def check_attacks():
    rng = np.random.default_rng(832)
    b = .005
    b0 = math.sqrt(1+math.sin(4*b))
    for ell in np.linspace(0,1,37):
        sat, p = twirl([math.sqrt(1-ell)*np.diag(np.exp(1j*b*par)),
                        math.sqrt(ell)*np.diag(np.exp(1j*math.pi/8*par))@np.kron(X,I)])
        check(p,ell)
        check(sat,b0+(math.sqrt(2)-b0)*ell)
    for _ in range(450):
        m = rng.normal(size=(5,4))
        m /= norm(m,axis=0)
        ops = []
        for row in m:
            a,d = [np.linalg.qr(rng.normal(size=(2,2))+1j*rng.normal(size=(2,2)))[0]
                   for _ in [0,1]]
            ops.append(np.kron(a,d)@np.diag(row*np.exp(1j*rng.uniform(-b,b)*par)))
        h,ell = twirl(ops)
        assert abs(h)<=b0+(math.sqrt(2)-b0)*ell+1e-12
    C,S = math.cos(math.pi/8),math.sin(math.pi/8)
    ops = [np.kron(((I+X)+sign*1j*(I-X))/2,I) @ np.diag((C+sign*S*par)/math.sqrt(2))
           for sign in [1,-1]]
    raw = score(sum(rho(k@pp) for k in ops))
    check(raw,math.sqrt(2))
    h,ell = twirl(ops)
    print("Feedback attack unmasked %.9f, masked %.9f, leakage %.9f" % (raw,h,ell))
    hh = np.kron(I,(X+Z)/math.sqrt(2))
    cx = hh@np.diag([1,1,1,-1])@hh
    close = cx@np.kron(I, np.diag(np.exp(1j*math.pi/8*np.diag(Z))))@cx
    check(close,np.diag(np.exp(1j*math.pi/8*par)))
    check(twirl([close]),[math.sqrt(2),0])
    print("450 masked channels, 37 saturations and closed-path counterexample checked")

if __name__=="__main__":
    check_identities()
    check_reconstruction()
    check_diffusion()
    check_attacks()
