#!/usr/bin/env python3
"""Independent matrix diagnostics for Paper II, sections 4 and 5.

Requires NumPy. Uses literal pure-state channel entries and full matrix
products. None of the universal inequalities depends on these examples.
"""
from math import exp, pi, sqrt
import numpy as np
from finite_paths import DATA, MINIMA
from grid_limit import H, LOW
from threshold import U

Z = np.diag([1., -1.])


def transverse(phi):
    m = np.exp(1j*phi)
    return np.array([[0, m.conjugate()], [m, 0]])


def direct(k, K, y, w, a, phi):
    """Apply the multiplier in the 2N-dimensional product basis."""
    n = len(y)
    x = np.repeat([0., K/k], n)
    Y = np.tile(y, 2)
    psi = np.kron(np.sqrt([a, 1-a]), w)
    dx, dy = x[:, None]-x, Y[:, None]-Y
    xy = x*Y
    phase = np.exp(1j*k*(xy[:, None]-xy))
    rho = np.outer(psi, psi.conj())*phase*np.exp(-.5*(dx**2+dy**2+2*k*dx*dy))
    assert abs(np.trace(rho)-1) < 1e-12
    assert np.linalg.eigvalsh(rho)[0] > -1e-12
    score = 0.
    for sign in (-1, 1):
        block = np.kron(Z+sign*transverse(phi), np.eye(n)) @ rho
        coefficient = np.trace(block.reshape(2, n, 2, n), axis1=0, axis2=2)
        score += abs(np.linalg.eigvalsh(coefficient)).sum()
    return score


def registers():
    for (kk, kshift, aa, rot, yy, weights), low in zip(DATA, MINIMA, strict=True):
        if aa == 50000:
            yy = [-u for u in yy[::-1]]+yy
            weights = weights[::-1]+weights
        y = np.array(yy)/1.e5
        w = weights/np.linalg.norm(weights)
        score = direct(kk/1.e5, kshift/1.e5, y, w, aa/1.e5, rot*pi/2)
        assert score > 2+low/1.e6
        print(f'N={len(y):2d} k={kk/1.e5:.5f} direct score {score:.11f}')
    for n, k, m, expected in [(24, .97, 3, 2.07143), (48, .95, 4, 2.04046)]:
        K = sqrt(pi*m)
        y = (np.arange(n)-(n-1)/2)*pi/(2*K)
        w = sqrt(2/(n+1))*np.sin((np.arange(n)+1)*pi/(n+1))
        score = direct(k, K, y, w, .5, 0.)
        print(f'N={n:2d} k={k:.5f} sine grid, optimal response {score:.11f}')
        assert abs(score-expected) < .000005


def long_grid():
    # Keep complex phases and many edges. Discarded Gaussian mass below 1e-60.
    x, weights = np.polynomial.legendre.leggauss(80)
    xi = np.r_[(x+1)/4, (x+3)/4]
    weights = np.tile(weights/4, 2)
    h = float(H)
    t = xi[:, None]+np.arange(-4, 4)
    f = sqrt(h/pi)*np.exp(-h*t**2)
    for C in (1., 1.4, 3.):
        V = exp(-h*float(LOW))
        out = 0.
        for sign in (-1, 1):
            A = np.zeros((len(xi), 9, 9), complex)
            for i in range(8):
                A[:, i, i] += f[:, i]/2
                A[:, i+1, i+1] -= f[:, i]/2
                A[:, i, i+1] = sign*V*np.exp(-2j*C*h*t[:, i])*f[:, i]/2
                A[:, i+1, i] = A[:, i, i+1].conj()
            out += weights @ abs(np.linalg.eigvalsh(A)).sum(axis=1)
        assert 2.+1.6e-9 < out < 2.+3.e-9
        print(f'Long register with nine orthogonal shifts, C={C}: {out:.13f}')


def sylvester(A, B):
    """Hermitian solution of (A H + H A)/2 = B on the supported block."""
    w, V = np.linalg.eigh(A)
    W = w[:, None]+w
    t = V.conj().T @ B @ V
    t = np.divide(2*t, W, out=np.zeros_like(t), where=W>1e-13)
    return V @ t @ V.conj().T


def blocks():
    rng = np.random.default_rng(12811)
    worst = 0.
    for k in range(400):
        h = rng.uniform(5.25, 16)
        R0 = exp(-2*h*float(U))
        a = rng.uniform(.5, .99)
        b = 1-a
        R = 4*a*b*R0
        x, y = 10.**rng.uniform(-1.5, .1, 2)
        if k % 20 == 0:
            a = b = .5
            R = R0
            x = y = 1.
        s, t, z = a*x, b*y, a*y-b*x
        c = abs(z)*(1+R*min(x, y)/(2*max(x, y)))
        d = min((t+c)*x/y, (s+c)*y/x, rng.uniform(.68, .9998)*sqrt(s*t))
        det = s*t-d*d
        alpha = rng.uniform(1., 1.3)
        M = alpha*np.array([[s, 0, d], [0, c, 0], [d, 0, t]])
        # Generate non-orthogonal physical vectors with the phase shifts.
        p = rng.dirichlet(np.ones(5))
        Ypos = rng.uniform(-5., 5., 5)
        v = np.sqrt(p[:, None])*np.exp(1j*Ypos[:, None]*np.arange(-1, 2))
        v *= np.exp(1j*rng.uniform(-pi, pi, 3))
        G = v.conj().T @ v
        g1, g2 = abs(G[0, 1]), abs(G[0, 2])
        J = sqrt(R)*np.diag([x, y], 1)/2
        inputs = [np.diag([s, z, -t]), J+J.T, 1j*(J-J.T)]
        A, X, Y = (v @ sylvester(M, D) for D in inputs)
        def inner(U, V):
            return np.trace(M @ U.conj().T @ V).real
        def norm(U):
            return inner(U, U)
        h1, h2 = np.linalg.solve(M[::2, ::2]/alpha+c*np.eye(2), [x, y])
        v1, mv2 = np.linalg.solve(M[::2, ::2]/alpha+c*np.eye(2), [x, -y])
        v2 = -mv2
        Tz = s+t+(z*z/c if c else 0)
        base = alpha*(s+t+c)+(Tz+R*(x*h1+y*h2))/alpha
        O = 2*((alpha-1/alpha)*d+R*c*h1*h2/alpha)
        diff = abs(norm(v)+norm(A)+norm(X)-base-O*G[0, 2].real)
        worst = max(worst, diff)
        assert diff < 2.e-10
        assert norm(A) >= (Tz-2*d)/alpha-1.e-10
        assert norm(Y) <= R*(x*v1+y*v2+2*c*v1*v2)/alpha+1.e-10
        assert abs(inner(A, Y)) <= sqrt(R)*g1*(abs(x+(z-c)*v1)+abs(y-(z+c)*v2))/alpha+1.e-10
        # The best Hermitian fit for this triple can only reduce the residual
        # relative to a fit constrained to use a single B across all triples.
        B = sylvester(v @ M @ v.conj().T, v @ inputs[0] @ v.conj().T)
        loss = norm(A-B @ v)
        if c:
            C1 = (c+abs(z))**2*det/(c*alpha*(det+c*(s if z>=0 else t)))
            assert loss >= C1*g1**2-1.e-10
        assert loss >= 4*det*g2**2/(alpha*(s+t+2*d))-1.e-10
    print(f'400 triple tests passed, including zero central weight. Maximum identity error {worst:.2e}.')



def second_moment():
    # Physical root vectors, including wrap-around aliases of all moments.
    # No Cholesky factor, tridiagonal matrix, or 5-site truncation.
    x, weights = np.polynomial.legendre.leggauss(112)
    xi = np.r_[(x+1)/4, (x+3)/4]
    weights = np.tile(weights/4, 2)
    h = 9.89
    t = xi[:, None]+np.arange(-5, 5)
    f = sqrt(h/pi)*np.exp(-h*t**2)
    for u, count, rho, target in [(.1479886, 11, 0., -1.6095e-7),
                                   (.1479886, 7, .0024, 6.1194e-8),
                                   (.14798865, 7, .0024, 1.0120e-8)]:
        theta = 2*pi*np.arange(count)/count
        w = (1+2*rho*np.cos(2*theta))/count
        assert np.min(w)>0 and abs(w.sum()-1)<1.e-14
        a = np.exp(1j*theta*t[:, :, None])*np.sqrt(w)
        b = a*np.exp(1j*theta)
        cross = exp(-u*h)*np.exp(-2j*h*t)
        def pair(c, A, B):
            return A.transpose(0,2,1)@((c*f)[:,:,None]*B.conj())
        P = pair(1, a, a)-pair(1, b, b)
        H = pair(cross, a, b)+pair(cross.conj(), b, a)
        score = sum(weights@abs(np.linalg.eigvalsh((P+s*H)/2)).sum(1)
                    for s in (-1, 1))
        print(f'{count} roots, u={u}, rho={rho:.4g} direct limiting excess = {score-2:+.11g}')
        assert abs(score-2-target)<1.e-11


def translated_axes():
    rng = np.random.default_rng(312016)
    worst = 0.
    for k in range(600):
        m, x, z = rng.uniform(0., .07), rng.random(), rng.random()
        if k%10==0:
            x = [0., 1., .5, (1+m)/2][(k//10)%4]
        if k%9==0:
            z = float(k%2)
        a, b, y = (1+m)/2, (1-m)/2, 1-x
        t, r = x-y, x*y
        D = np.diag([a*x, a*y-b*x, -b*y])*z
        J = np.diag([x, y], 1)*sqrt(1-z*z)/2
        D += J+J.T
        T = abs(np.linalg.eigvalsh(D)).sum()
        s = 1 if t>=m else -1
        val = ((T+s*m*z)*(T*T-1+2*r+r*(1+m*m)*z*z)
               -r*abs(t-m)*z*(1-m*m*z*z))
        worst = max(worst, abs(val))
        assert abs(val)<1.e-13 and T>=sqrt(1-2*r-r*(1+m*m)*z*z)-2.e-14
        angles = rng.uniform(-12, 12, size=(5,1))
        w = np.sqrt(rng.dirichlet(np.ones(5)))[:,None]
        freq = rng.uniform(92500, 1.e6)
        start = rng.uniform(-2, 2)
        azimuth = rng.uniform(-pi, pi)
        G = np.zeros((3,3), complex)
        score = 0.
        for kappa in (-1, 0, 1):
            delta = 2*pi*kappa/(3*freq)
            pos = start+delta+np.arange(3)
            psi = np.cumsum(np.r_[0., freq*pos[:2]-azimuth])
            W = w*np.exp(1j*(angles*pos+psi))
            G += W.conj().T@W/3
            score += abs(np.linalg.eigvalsh(W@D@W.conj().T)).sum()/3
        assert np.linalg.norm(G-np.eye(3))<3.e-9 and score<T+3.e-9
    print(f'600 translated triple tests passed. Largest cubic residual {worst:.2e}.')


def angular_envelope():
    # Sample the compiled upper cubics against direct triple spectra.
    from fast_limit import F, SCALE, ARCS, cubics, sources
    cells=[(F('9.88'),F('9.89'),F(1),F('1.0625'),128)]
    env=cubics(cells)
    index, data=sources(cells)
    for k,(h,q,n,ms,loss) in enumerate(index):
        f=list(map(int,data.splitlines()[1+(k//2)*4].split()))
        assert 2*sum(f)==ms
        pairs=[]
        for j in range(n//2):
            l,y,r=f[n-1-j],f[j],f[n+j]
            t = y*l//(l+r) if l+r else y
            pairs.extend([(l,t),(t,l),(y-t,r),(r,y-t)])
        x,y=np.array(pairs,dtype=float).T/SCALE
        assert abs((x+y).sum()-ms/SCALE)<1.e-15
        a=float(q*q/(1+q*q))
        b=1-a
        for B,(lo,hi) in zip(env[h,q,n][1],ARCS):
            for fz in np.linspace(0,1,37):
                z=(lo+(hi-lo)*fz)/10
                D=np.zeros((len(pairs),3,3))
                D[:,0,0],D[:,1,1],D[:,2,2]=a*x*z,(a*y-b*x)*z,-b*y*z
                D[:,1,0]=x*sqrt(1-z*z)/2
                D[:,2,1]=y*sqrt(1-z*z)/2
                actual=abs(np.linalg.eigvalsh(D,UPLO='L')).sum()
                b0,b1,b2,b3=np.asarray(B)/SCALE
                upper=(b0*(1-fz)**3+3*b1*fz*(1-fz)**2
                       +3*b2*fz**2*(1-fz)+b3*fz**3)
                assert actual<=upper+1.e-14 and upper-actual<.002
    print('444 direct sums checked against the three polynomial pieces.')


if __name__ == '__main__':
    registers()
    long_grid()
    second_moment()
    blocks()
    translated_axes()
    angular_envelope()
