"""Independent finite-dimensional checks of Part III's displacement protocols.

NumPy is used only for diagnostics. A truncated Fock simulation checks
the order of the displacement operators. A separate set of multimode
tests starts from covariance data and a negative PPT direction. Other
checks use a finite eight-branch decoder and Gaussian control quadrature.
"""
from fractions import Fraction
from itertools import product
import numpy as np

rng = np.random.default_rng(2026122903)
J = np.array([[0., 1.], [-1., 0.]])
w = np.exp(2j*np.pi*np.arange(3)/3)
Fourier = np.array([w**k for k in range(3)]).conj()/np.sqrt(3)
kraus = [Fourier[:2], np.stack([Fourier[2], np.zeros(3)])]
decoder = [np.kron(a, b) for a, b in product(kraus, repeat=2)]


def close(x, y, tol=4e-12):
    delta = np.max(np.abs(np.asarray(x)-np.asarray(y)))
    if delta > tol:
        raise ArithmeticError(delta)
    return delta


def decode(x):
    return sum(k @ x @ k.conj().T for k in decoder)


def currents(a, b):
    return np.array([2*np.real(np.concatenate([r*a, u*b])) for r, u in product(w, repeat=2)])


def kernel(ell, V, Omega):
    delta = ell[:, None, :] - ell[None, :, :]
    return (-np.einsum('sti,ij,stj->st', delta, V, delta)
            - 1j*(ell @ Omega @ ell.T))/2


def check_fock():
    n = 30
    a = np.diag(np.sqrt(np.arange(1, n)), 1)
    coeff = np.array([1., 1j])/np.sqrt(2)
    ell = currents(coeff, coeff)
    err = 0.
    for lam, g in product([0., .12, .32], [.03, .17, .45]):
        p = lam**2/(1-lam**2)
        V = np.eye(4)*(.5+p)
        V[:2, 2:] = V[2:, :2] = np.diag([1., -1.])*lam/(1-lam**2)
        z = kernel(ell, V, np.kron(np.eye(2), J))
        gates = []
        for phase in w:
            H = phase*a + phase.conjugate()*a.T
            levels, vecs = np.linalg.eigh(H)
            gates.append((vecs*np.exp(-1j*g*levels)) @ vecs.conj().T)
        psi = np.diag(np.sqrt(1-lam**2)*lam**np.arange(n))
        # Conditional joint Fock kets, retained in matrix form before flattening.
        Y = np.stack([(U @ psi @ W.T).ravel()/3 for U, W in product(gates, repeat=2)])
        rho = Y @ Y.conj().T
        err = max(err, close(rho, np.exp(g*g*z)/9))
        if lam == .32 and g == .17:
            v = np.array([1., 0, 0, -1.])/np.sqrt(2)
            fidelity = (v @ decode(rho) @ v).real
            if fidelity <= .5:
                raise ArithmeticError(fidelity)
            print(f'Two-mode example lam=.32, g=.17, fidelity {fidelity:.10f}')
    print(f'9 independent 30-level Fock simulations, largest entry error {err:.2e}')

    # Non-Gaussian (|00> + r |11>)/sqrt(1+r^2) and the weak-coupling slope.
    r = .4
    psi = np.zeros((n, n))
    psi[0, 0], psi[1, 1] = np.array([1., r])/np.sqrt(1+r*r)
    target = np.array([1., 0, 0, -1.])/np.sqrt(2)
    gap = (r-r*r)/(1+r*r)
    slopes = []
    for g in (.008, .004):
        gates = []
        for phase in w:
            levels, vecs = np.linalg.eigh(phase*a+phase.conjugate()*a.T)
            gates.append((vecs*np.exp(-1j*g*levels)) @ vecs.conj().T)
        Y = np.stack([(U @ psi @ W.T).ravel()/3 for U, W in product(gates, repeat=2)])
        out = decode(Y @ Y.conj().T)
        slopes.append(((target @ out @ target).real-.5)/g**2)
    close((4*slopes[1]-slopes[0])/3, gap, 1e-8)
    print(f'Non-Gaussian input, measured weak-coupling slopes {slopes[0]:.7f}, '
          f'{slopes[1]:.7f} tending to {gap:.7f}.')


def passive(n):
    U, _ = np.linalg.qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))
    return np.kron(U.real, np.eye(2))-np.kron(U.imag, J)


def gaussian(n):
    squeeze = np.exp(rng.uniform(-1.1, 1.1, size=n)[:, None]*np.array([1., -1.]))
    S = (passive(n)*squeeze.ravel()) @ passive(n)
    thermal = np.repeat(.5+rng.uniform(0., .04, size=n), 2)
    return (S*thermal) @ S.T


def check_ppt():
    done = 0
    worst = 0.
    for m, n in [(1, 1), (2, 1), (1, 3), (2, 2), (3, 3)]:
        k = 2*m
        omega = np.kron(np.eye(m+n), J)
        transposed = omega.copy()
        transposed[k:, k:] *= -1
        for _ in range(40):
            V = gaussian(m+n)
            covariance = V+.5j*omega
            if np.linalg.eigvalsh(covariance)[0] < -1e-12:
                raise ArithmeticError('input is unphysical')
            vals, vecs = np.linalg.eigh(V+.5j*transposed)
            if vals[0] > -1e-4:
                continue
            a, b = vecs[:k, 0], vecs[k:, 0].conj()
            pa = np.vdot(a, covariance[:k, :k] @ a).real
            pb = np.vdot(b, covariance[k:, k:] @ b).real
            cross = a @ V[:k, k:] @ b
            close(vals[0], pa+pb+2*cross.real)
            d = abs(cross)-.5*(pa+pb)
            if d <= 0:
                raise ArithmeticError('negative PPT direction did not give a witness')
            ell = currents(a, b)
            z = kernel(ell, V, omega)
            B = abs(z).max()
            g2 = 3*d/(2*np.sqrt(2)*B**2)
            v = np.array([1., 0, 0, -cross/abs(cross)])/np.sqrt(2)
            W = np.outer(v, v.conj()) - .5*np.eye(4)
            worst = max(worst, close(np.trace(W @ decode(z/9)), d))
            out = decode(np.exp(g2*z)/9)
            gap = np.trace(W @ out).real
            close(out.trace(), 1)
            if gap < g2*d/2-1e-14 or abs(gap-g2*d) > np.sqrt(2)/3*g2*g2*B*B+1e-14:
                raise ArithmeticError((gap, d*g2, B))
            done += 1
    if done < 175:
        raise ArithmeticError('insufficient examples')
    print(f'{done} NPT examples on 2 to 6 modes, largest g^2 coefficient error {worst:.2e}')


def ring(n, x, V):
    """Four success-block entries and both decoders, from the exact Weyl kernel."""
    a = np.array([1., 1j])/np.sqrt(2)
    u = np.exp(2j*np.pi*np.arange(n)/n)
    L = 2*np.real(np.outer(u, a))
    ell = np.column_stack((L.repeat(n, axis=0), np.tile(L, (n, 1))))
    z = kernel(ell, V, np.kron(np.eye(2), J))
    # Work with the increments above the zero-coupling matrix.
    delta = np.expm1(x*z)/(n*n)
    f = np.stack([u**0, u])/np.sqrt(n)
    projector = np.kron(f, f).conj()
    increment = projector @ delta @ projector.conj().T
    prob = 1+increment.trace().real
    excess = -increment[3, 0].real-.5*(increment[1, 1]+increment[2, 2]).real
    m = np.einsum('ijkj->ik', delta.reshape(n, n, n, n))
    single = (f[1].conj() @ m @ f[1]).real
    other = np.einsum('ijil->jl', delta.reshape(n, n, n, n))
    other_single = (f[1].conj() @ other @ f[1]).real
    local = -increment[3, 0].real+increment[3, 3].real-.5*(single+other_single)
    return local, prob, excess


def unequal_ring(na, nb, x, y, covariance_shift):
    """Two independent rings, with local reset but no common flag."""
    u = np.exp(2j*np.pi*np.arange(na)/na)
    v = np.exp(2j*np.pi*np.arange(nb)/nb)
    current = np.array([1., 1j])/np.sqrt(2)
    a = 2*np.sqrt(x)*np.real(np.outer(u, current))
    b = 2*np.sqrt(y)*np.real(np.outer(v, current))
    ell = np.column_stack((a.repeat(nb, axis=0), np.tile(b, (na, 1))))
    # The vacuum term is analytic. Form the covariance change directly,
    # even when p is much smaller than the precision of 1/2+p.
    z0 = kernel(ell, .5*np.eye(4), np.kron(np.eye(2), J))
    change = kernel(ell, covariance_shift, np.zeros((4, 4)))
    delta = np.exp(z0)*np.expm1(change)/(na*nb)
    from math import factorial
    def false_positive(n, radius):
        return np.exp(-radius)*sum(radius**i/factorial(i) for i in range(n-1, 120, n))
    fa, fb = false_positive(na, x), false_positive(nb, y)
    vacuum = fa*fb-(fa+fb)/2
    one_a, one_b = u/np.sqrt(na), v/np.sqrt(nb)
    z0 = np.ones(na*nb)/np.sqrt(na*nb)
    both = np.kron(one_a, one_b)
    joint = np.vdot(both, delta @ (both-z0))
    single = np.kron(np.outer(one_a, one_a.conj()), np.eye(nb))
    single += np.kron(np.eye(na), np.outer(one_b, one_b.conj()))
    return vacuum+joint.real-.5*np.trace(single@delta).real


def check_unequal():
    """Compare unequal counts and radii on physical elliptical Gaussian inputs."""
    from math import factorial
    flip = np.diag([1., 1., 1., -1.])
    omega = np.kron(np.eye(2), J)
    for n in (3, 4, 5, 6):
        worst = 0.
        cases = 0
        for d in (1e-5, 1e-9, 1e-20, 1e-40):
            for ratio in (.5, 2., -np.log(d)):
                p, m = d*ratio, d*(1+ratio)
                v = p-d*d/(1-2*d)
                for shape in (0j, .53-.23j, .6+.8j):
                    l = v*shape
                    L = np.array([[l.real, l.imag], [l.imag, -l.real]])
                    A = p*np.eye(2)+L
                    C = m*np.eye(2)+L
                    V = flip @ np.block([[A, C], [C, A]]) @ flip
                    assert np.linalg.eigvalsh(.5*np.eye(4)+V+.5j*omega)[0] >= -2e-15
                    D = 2*d+d*d/p
                    x = (factorial(n-2)*D)**(1/(n-2))
                    y = x*(m/p)**2
                    estimate = (n-2)/(2*(n-1))*x*D
                    # Compare a one-step count increase with a larger ring.
                    for b in (n+1, n+3):
                        obtained = unequal_ring(n, b, x, y, V)
                        assert np.isfinite(obtained)
                        cases += 1
                        if d == 1e-40:
                            worst = max(worst, abs(obtained/estimate-1))
                    base = (factorial(n-2)*d)**(1/(n-2))
                    close(unequal_ring(n, n, base, base, V), ring(n, base, .5*np.eye(4)+V)[0])
        assert worst < (1e-9, 1e-9, 1e-7, 1e-5)[n-3]
        print(f'{cases} ring checks with Alice N={n}, Bob N+1 or N+3: worst relative leading error at d=1e-40 {worst:.6g}')


def check_finite():
    """Compare first covariance derivatives to discrete Fourier coefficients."""
    from math import factorial
    flip = np.diag([1., 1., 1., -1.])
    omega = np.kron(np.eye(2), J)
    total = 0
    worst = 0
    for d, p in ((.00047,.00063),(.00028,.00035),(.0001,.0011)):
        L = p*np.array([[.15, .12],[.12, -.15]])
        A = (.5+p)*np.eye(2)+L
        C = (p+d)*np.eye(2)+L
        V = flip @ np.block([[A, C], [C, A]]) @ flip
        if np.linalg.eigvalsh(V+.5j*omega)[0] < -1e-14:
            raise ArithmeticError('matched covariance')
        m = p+d
        for na, nb, u, ratio in ((3, 3, d, 1), (3, 4, d*(1+m/p), m/p),
                                 (4, 4, .025, 1)):
            y = ratio**2*u
            ex, ey = u**(na-1)/factorial(na-1), y**(nb-1)/factorial(nb-1)
            lower = (d*(u+y)/2-(ex+ey)/2-144*m*m*(u+y)**2
                     -m*((u+y)/2-ratio*u*(1-u-ex)*(1-y-ey)))
            value = unequal_ring(na, nb, u, y, V-.5*np.eye(4))
            if value < lower-2e-16:
                raise ArithmeticError(('finite local rings', na, nb, value, lower))
        for n in (5,6,8,11,12):
            for x in (.12,.5,1.08):
                def weight(r):
                    return np.exp(-x)*sum(x**h/factorial(h) for h in range(r%n,80,n))
                a,b,c,e = map(weight,(0,-1,-2,1))
                pred = x*(a-b)**2*d-a*b-p*x*(c*a+e*b-2*a*b)
                observed = ring(n,x,V)[2]
                if abs(pred-observed) > 48*x*x*m*m+2e-15:
                    raise ArithmeticError('finite strength remainder')
                step = .001
                direct = (ring(n,x,.5*np.eye(4)+step*(V-.5*np.eye(4)))[2]
                         -ring(n,x,.5*np.eye(4)-step*(V-.5*np.eye(4)))[2])/(2*step)
                worst = max(worst, close(direct,pred+a*b,2e-12))
                total += 1
    print(f'{total} finite ring formulas checked, largest slope error {worst:.2e}')


def check_cost():
    # Physical matched covariances constructed without any Weyl-field spectral input.
    omega = np.kron(np.eye(2), J)
    flip = np.diag([1., 1., 1., -1.])
    for d in (1e-4, 1e-7):
        p = -np.log(d)*d/np.pi
        L = p*np.array([[.15, .12], [.12, -.15]])
        A = (.5+p)*np.eye(2)+L
        C = (p+d)*np.eye(2)+L
        V = flip @ np.block([[A, C], [C, A]]) @ flip
        if np.linalg.eigvalsh(V+.5j*omega)[0] < -1e-14:
            raise ArithmeticError('matched covariance')
        ratios = []
        for n in (3, 4, 5):
            from math import factorial
            x = (factorial(n-2)*d)**(1/(n-2))
            pred = x*d*(n-2)/(n-1)
            local, _, _ = ring(n, x, V)
            ratios.append(local/pred)
        _, success, gap = ring(16, .5, V)
        ratio = gap/(d/(2*np.e))
        print(f'Matched d={d:g}, N=3,4,5 signal/leading term: ' +
              ', '.join(f'{v:.7f}' for v in ratios))
        print(f'  N=16 common-flag success {success:.8f}, excess/(d/(2e)) {ratio:.7f}')
        if d == 1e-7:
            if max(abs(x-1) for x in ratios)>.12 or abs(ratio-1)>.0005:
                raise ArithmeticError(('probe asymptotics', ratios, ratio))
            close(success, np.exp(-1.), 5e-6)


def check_eight():
    """Direct Weyl matrix and decoded witness, with no photon cutoff in the score."""
    alpha = np.r_[0., np.exp(2j*np.pi*np.arange(7)/7)/np.sqrt(2)]
    weights = np.r_[.25, np.full(7, 3/28)]
    close(weights.sum(), 1)
    close(weights @ alpha, 0)
    close(weights @ abs(alpha)**2, 3/8)
    v = np.empty((8, 28), complex)
    v[:, 0] = np.sqrt(weights)*np.exp(-abs(alpha)**2/2)
    for h in range(1, v.shape[1]):
        v[:, h] = alpha*v[:, h-1]/np.sqrt(h)
    u = -alpha.conj()[:, None]*v
    u[:, 1:] += v[:, :-1]*np.sqrt(np.arange(1, v.shape[1]))
    b1 = u[:, 1] - v[:, 0]*np.vdot(v[:, 0], u[:, 1])/np.vdot(v[:, 0], v[:, 0])
    basis = np.stack((v[:, 0], v[:, 1], u[:, 0], b1), axis=1)
    basis /= np.linalg.norm(basis, axis=0)
    close(basis.conj().T @ basis, np.eye(4))
    E = basis[:, 2:] @ basis[:, 2:].conj().T
    L = basis[:, :2] @ basis[:, 2:].conj().T
    e, t, c = np.vdot(v, E @ v).real, np.vdot(u, E @ u).real, np.vdot(v, L @ u)
    close(c.imag, 0)
    if not (e < .0000107 and t < .2679 and .4961 < c.real < .5):
        raise ArithmeticError(("eight control responses", e, t, c))
    I = np.eye(8)
    pair = np.kron(L, L)
    W = (pair + pair.conj().T - np.kron(I, E) - np.kron(E, I))/2 + np.kron(E, E)
    close(np.max(np.abs(np.linalg.eigvalsh(W))), .5)

    # D(alpha) = exp(-i ell.R). Use the exact pre-decoding matrix.
    ell = np.sqrt(2)*np.column_stack((-alpha.imag, alpha.real))
    ell = np.column_stack((ell.repeat(8, axis=0), np.tile(ell, (8, 1))))
    amp = np.sqrt(np.kron(weights, weights))
    omega = np.kron(np.eye(2), J)
    flip = np.diag([1., 1., 1., -1.])
    scores = []
    for (d, m), phase in product(((.00047146, .00125), (.000472, .00104),
                                  (.00048, .00051)), (0., .7, .3+.6j)):
        p, l = m-d, (m-d)*phase
        anisotropy = np.array([[l.real, l.imag], [l.imag, -l.real]])
        A, C = (.5+p)*np.eye(2)+anisotropy, m*np.eye(2)+anisotropy
        V = flip @ np.block([[A, C], [C, A]]) @ flip
        if np.linalg.eigvalsh(V+.5j*omega)[0] < -1e-12:
            raise ArithmeticError("unphysical pair")
        probe = np.outer(amp, amp)*np.exp(kernel(ell, V, omega))
        excess = np.trace(probe @ W).real
        if not excess >= c.real**2*m-t*p-e-11*m**2 > 7.11e-5:
            raise ArithmeticError(("eight-branch witness", excess))
        scores.append(excess)
    print(f'Eight-branch decoder, {len(scores)} synthetic matched inputs, '
          f'minimum exact-kernel excess {min(scores):.8e}.')


def check_budget():
    """Gaussian control and recovery diagnostics, independent of the spectrum."""
    from readout import witness
    radial, weight = np.polynomial.laguerre.laggauss(40)
    angles = np.exp(2j*np.pi*np.arange(32)/32)
    for S in (.25, 1., 2.):
        u, tau = 1/(1+S), S/(1+S)
        alpha = (np.sqrt(S*radial)[:, None]*angles).ravel()
        prob = np.repeat(weight/len(angles), len(angles))
        close(prob @ abs(alpha)**2, S)
        for z in (.12+.15j, -.7j, .95-.3j):
            char = prob @ np.exp(z*alpha.conj()-z.conjugate()*alpha)
            close(char, np.exp(-S*abs(z)**2))
            # Vacuum noise of pure loss, then the vacuum noise of amplification.
            close(char, np.exp(-((1-u)/u + (1/u-1))*abs(z)**2/2))

        # Vacuum control vectors and orthogonalized one-photon vectors
        # at fixed final number h. Their squared norm ratio tends to tau.
        v = np.sqrt(prob)*np.exp(-abs(alpha)**2/2)
        for h in range(8):
            if h == 0:
                b = -alpha.conj()*v
            else:
                prev, v = v, alpha*v/np.sqrt(h)
                b = np.sqrt(h)*prev-alpha.conj()*v
                b -= prev*(np.vdot(prev, b)/np.vdot(prev, prev))
            close(np.vdot(b, b)/np.vdot(v, v), tau, 2e-8)
        d = 1e-7
        p = -np.log(d)*d/np.pi
        ratio = witness(tau*d, tau*p, tau*p*(.2+.3j))/d
        close(ratio, tau, 2e-6)
        print(f'S={S:g}, recovered reset excess/d {ratio:.7f}, limit {tau:.7f}.')


if __name__ == '__main__':
    check_fock()
    check_ppt()
    check_finite()
    check_cost()
    check_unequal()
    check_eight()
    check_budget()
    a = Fraction(8, 5)
    ratio = 16*a**6/315*(1+22*a*a/144+1104*a**4/(144*495))
    if ratio <= Fraction(127, 100):
        raise ArithmeticError(ratio)
    print(f'Pulse moment ratio is at least {float(ratio):.8f} given the two pulse inequalities.')
