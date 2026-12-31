"""NumPy cross-checks for Paper II, Appendices D and E. These are diagnostics.

Apply the physical generator before undoing the input filters. Compare
with the two sets of six analytic blocks. Also execute finite normalized
steps and the four-qubit gate circuit directly on density matrices.
"""
from itertools import product
from math import sqrt

import numpy as np


I = np.eye(2)
X = np.array([[0, 1], [1, 0]])
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1, -1])
axes = np.array([X, Y, Z])
XX, YY, ZZ = products = np.array([np.kron(a, a) for a in axes])
ZA, ZB = np.kron(Z, I), np.kron(I, Z)
eye = np.eye(4)
w0 = 1 - 1/sqrt(2)
S3 = sqrt(7 + 3*sqrt(5))/2
s3 = (S3-1)/(S3+1)
alpha_star = ((1-s3)/(2*s3))**2


def check(actual, reference, tol=2e-10):
    error = np.max(np.abs(np.asarray(actual)-np.asarray(reference)))
    if not error < tol:
        raise ArithmeticError((actual, reference, error))
    return error


def apply(K, rho):
    return K @ rho @ K.conj().T


def bell(entries):
    return (eye+np.einsum("i,ijk->jk", entries, products))/4


def spin(rho):
    return np.einsum("ijk,kj->i", products, rho).real


def comm(A, rho):
    return A @ rho - rho @ A


def generator(rho, ga, gb, h, w):
    cross = sqrt(ga*gb)
    return (-1j*w*cross/4*comm(ZZ, rho)
            - (ga*comm(ZA, comm(ZA, rho)) + gb*comm(ZB, comm(ZB, rho))
               + 2*h*cross*comm(ZA, comm(ZB, rho)))/8)


def derivative(rho, f, g, *rates):
    K = np.kron(f, g)
    raw = apply(K, generator(apply(np.linalg.inv(K), rho), *rates))
    return raw - rho*np.trace(raw)


def vectors(f, rate):
    H = sqrt(rate)*f @ Z @ np.linalg.inv(f)
    coeff = np.einsum("ijk,kj->i", axes, H)/2
    return coeff.real, coeff.imag


def forms(s, xi, stage):
    """From the two explicit block tables, without using the generic formula."""
    r, E = (1-s)*xi, xi@xi
    t = sqrt(max(0, (3*E-1)/2))
    alpha = (1-s)**2*(1-E)/(2*s*s)
    b = 3*w0/(2-t)
    D = 1-b*E
    A = (1+s)/(1-s)/D
    L = A*(1-b*xi)
    m = np.median(r)
    _, y, z = xi
    if stage == 1:
        M = m*m+alpha*s*(2*m+s)
    else:
        F = sqrt(b*(y+z)*(2-b*(y+z)))
        M = A*(1-s)/2*(y*(1-b*y)+z*(1-b*z)+(y-z)*F)
    blocks = []
    for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
        a, c = r[j], r[k]
        l = a+c
        if stage == 1:
            ap, am = (a-c)**2, (l+2*s)*(l+2*alpha*s)
            bp = a*a+c*c+2*alpha*s*(l+s)
            bm = a*a+c*c+2*s*l+2*alpha*s*s
            G = a*c+alpha*s*(l+s)
        else:
            ap, bp = (L[k]-L[j])*(a-c)/2, l*(L[j]+L[k])/2
            am, bm = (1+L[i])*(1+s-r[i])/2, (L[i]-1)*(1+s+r[i])/2
            G = (1+s-r[i]*L[i])/2
        blocks.append([[[ap, G-M], [G-M, bp]], [[am, -G-M], [-G-M, bm]]])
    return np.array(blocks)


def barriers():
    rng = np.random.default_rng(411)
    error, smallest = 0., 1.
    for index in range(72):
        t = [0., .5, .5][index] if index < 3 else rng.uniform(0, .5)
        angle = [0., np.pi/3, 0.][index] if index < 3 else rng.uniform(0, np.pi/3)
        xi = np.sort((1+2*t*np.cos(angle+np.arange(3)*2*np.pi/3))/3)[::-1]
        alpha = alpha_star if index < 3 else rng.uniform(4/3, alpha_star)
        S = sqrt(S3**2+(1-2*t)/4) + (0 if index < 3 else rng.uniform(0, .8))
        E = xi@xi
        for stage, s in enumerate((1/(1+sqrt(2*alpha/(1-E))), (S-1)/(S+1)), 1):
            blocks = forms(s, xi, stage)
            smallest = min(smallest, np.linalg.eigvalsh(blocks).min())
            rho = bell(-s-(1-s)*xi)
            f, g = (I+.14*(rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2)))
                    for _ in range(2))
            ga, gb = rng.uniform(.1, 3, size=2)
            x, u = vectors(f, ga)
            y, v = vectors(g, gb)
            for h, w in product((-1, 1), repeat=2):
                vec = np.stack([np.column_stack((x+sign*h*y, h*w*u+sign*w*v))
                                for sign in (1, -1)], axis=1)/sqrt(2)
                block_value = np.einsum("ijk,ijkl,ijl", vec, blocks, vec)
                dT = spin(derivative(rho, f, g, ga, gb, h, w))
                ds = -sum(dT)/2
                dr = -dT-ds
                if stage == 1:
                    de2 = (1-s)*(dr.sum()-xi@dr)
                    direct = 2*de2-4*alpha*s*ds
                else:
                    dE = 2*xi@(dr+xi*ds)/(1-s)
                    Q = (2-t)/w0-1-2*t*t
                    direct = -(1+s)*(2*ds/(1-s*s)+3*dE/(2*Q))
                error = max(error, check(block_value, direct))
    if smallest < -1e-12:
        raise ArithmeticError(("block minimum", smallest))
    print(f"Two barrier derivatives, 576 corner cases: max error {error:.2g}, "
          f"least block eigenvalue {smallest:.2g}")


def twirl(rho):
    average = sum(apply(np.kron(r, r), rho) for r in
                  (np.diag([1, 1j**k]) for k in range(4)))/4
    return (average + apply(XX, average))/2


def matching_step(rho, stage, ell, delta):
    """Build the actual inverse/direct filters and a finite channel."""
    d = -spin(rho)
    if stage == 1:
        s = d[2]
        a = (1+s)/2
        r = 3*(1-s*s)/(4*(a+s))
        transverse = r+1j
        ds = (-(1-s*s)*r*r/ell**2-(a+s)*r*r-s*(1+a)+1.5*(1-s*s)*r)
        expected = np.array([ds/2, ds/2, -ds])
    else:
        s = (sum(d)-1)/2
        t = (d[0]-d[2])/(1-s)
        y, z, h = (1+t)/3, (1-2*t)/3, (2-t)/3
        r = (sqrt(2)-1)*t/h
        transverse = 1+1j*r
        Q = (2-t)/w0-1-2*t*t
        ds = (1-s*s)*(t*r-h*r*r-2*y*r*r/ell**2)
        dt = -Q*r*(t-h*r)/t+6*y*z*r*r/ell**2
        b, D = w0/h, 1-(w0/h)*(1+2*t*t)/3
        check(2*ds/(1-s*s)+2*t*dt/Q, -4*y*(1-b*y)*r*r/(D*ell**2))
        expected = -ds*np.array([1-y, 1-y, 1-z])-(1-s)*dt/3*np.array([1, 1, -2])

    M = transverse*X + (ell-1j*r/ell)*Z
    rate = (np.trace(M@M)/2).real
    eigenvalues, vectors = np.linalg.eig(M)
    f = vectors[:, np.argsort(eigenvalues.real)[::-1]]
    check(sqrt(rate)*f@Z@np.linalg.inv(f), M)
    drho = twirl(derivative(rho, f, f, rate, rate, 1, 1))
    check(spin(drho), expected)

    # Entrywise exponential for g_A = g_B = g_AB = 4 omega = rate.
    channel = np.exp(delta*generator(np.ones((4, 4)), rate, rate, 1, 1))
    K = np.kron(f, f)
    inverse = np.linalg.inv(K)
    pre, post = inverse/np.linalg.norm(inverse, 2), K/np.linalg.norm(K, 2)
    result = twirl(apply(post, channel*apply(pre, rho)))
    probability = np.trace(result).real
    if not 0 < probability <= 1+1e-12:
        raise ArithmeticError("invalid success probability")
    return result/probability, np.log10(probability)


def finite_filter_sequence():
    summary = []
    for steps in (40, 160, 640):
        rho = bell([.5, .5, 0])
        log_prob = 0.
        for stage in (1, 2):
            if stage == 2:
                rho = apply(ZB, rho)
            for _ in range(steps):
                rho, cost = matching_step(rho, stage, 4., 1/steps)
                log_prob += cost
            check(generator(rho, 1, 1, 1, 1), np.zeros_like(rho))
            check(generator(rho.conj(), 1, 1, 1, -1), np.zeros_like(rho))
            if stage == 1:
                singlet = np.array([0, 1, -1, 0])/sqrt(2)
                check(rho@singlet, np.zeros(4))
            if np.linalg.eigvalsh(rho).min() < -1e-12:
                raise ArithmeticError("nonpositive density matrix")
            partial = rho.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)
            negativity = -np.linalg.eigvalsh(partial).min()
            check(negativity, (sum(abs(spin(rho)))-1)/4)
            if stage == 1:
                first = negativity
        print(f"Finite protocol, {steps} steps/stage, ell=4: "
              f"N1={first:.8f} N2={negativity:.8f} log10(P)={log_prob:.2f}")
        summary.append((first, negativity))
    if not .12 < summary[-1][0] < s3/2 or not .14 < summary[-1][1] < .162171:
        raise ArithmeticError("finite filter test")


def spin_envelope():
    """Evaluate the saturated curve and refilter full-rank and singular examples."""
    nodes, weights = np.polynomial.legendre.leggauss(32)
    def parameter(t):
        v = (t+.5)/2 + (.5-t)*nodes/2
        integral = (.5-t)/2*(weights @ (v/((2-v)/w0-1-2*v*v)))
        return np.tanh(np.arctanh(s3)+integral)

    def loss(c):
        if c <= s3:
            return 2*(alpha_star-1)*c*c
        lo, hi = 0., .5
        for _ in range(48):
            t = (lo+hi)/2
            if parameter(t) >= c:
                lo = t
            else:
                hi = t
        return 2*(1-c)**2*(1-lo*lo)/3-2*c*c

    rng = np.random.default_rng(108602)
    all_products = np.array([np.kron(a, b) for a, b in product(axes, repeat=2)])
    count, largest = 0, 0.
    for t in np.linspace(0, .5, 33):
        s = parameter(t)
        coeff = s+(1-s)*np.array([1+t, 1+t, 1-2*t])/3
        state = bell(-coeff)
        assert np.linalg.eigvalsh(state).min() > -1e-14
        largest = max(largest, check(np.sum(spin(state)**2)+loss(s), 1.))
        for _ in range(10):
            f, g = rng.normal(size=(2, 2, 2))+1j*rng.normal(size=(2, 2, 2))
            raw = apply(np.kron(f, g), state)
            norm = np.trace(raw).real
            concurrence = s*abs(np.linalg.det(f)*np.linalg.det(g))/norm
            assert 0 < concurrence <= s+1e-12
            T = np.einsum("ijk,kj->i", all_products, raw).real/norm
            assert T@T + loss(concurrence) <= 1+1e-12
            count += 1
    print(f"Spin envelope: 33 limiting states, residual {largest:.2e}, {count} product filters.")


def propagator(H, inverse_excess, duration):
    # Build the 16 x 16 Liouvillian in the matrix-unit basis and
    # exponentiate by Taylor expansion of a small step and squaring.
    joint = ZA+ZB
    def evolution(rho):
        return (-1j*comm(H, rho) - comm(joint, comm(joint, rho))/4
                - inverse_excess*(comm(ZA, comm(ZA, rho))+comm(ZB, comm(ZB, rho)))/4)
    L = np.array([evolution(e.reshape(4, 4)).ravel() for e in np.eye(16)]).T
    A = L*duration/256
    channel = term = np.eye(16)
    for k in range(1, 21):
        term = (A @ term)/k
        channel = channel+term
    for _ in range(8):
        channel = channel@channel
    return channel


def bilateral(pair, expected, label):
    filtered = apply(np.kron(I, X), pair)
    twirled = sum(apply(np.kron(a, a), filtered) for a in (I, X, Y, Z))/4
    # Basis |A1 B1 A2 B2>. Both target bits are flipped by their local controls.
    cnot = np.eye(16)[[(a << 2)+(a ^ b) for a in range(4) for b in range(4)]]
    after = apply(cnot, np.kron(twirled, twirled)).reshape(4, 4, 4, 4)
    kept = after[:, 0, :, 0]+after[:, 3, :, 3]
    P = np.trace(kept).real
    op = np.kron(X, (X-Y)/sqrt(2)+(X+Y)/sqrt(2))
    op += np.kron(Y, (X-Y)/sqrt(2)-(X+Y)/sqrt(2))
    score = np.trace(op @ kept).real/P
    overall = 2+P*(score-2)
    check([P, score, overall], expected, 1e-12)
    print(f"Direct circuit {label}: P={P:.12f}, CHSH={score:.12f}, overall={overall:.12f}")


def driven_circuit():
    H = -ZZ/2+(np.kron(X, I)+np.kron(I, X))/4+(ZA+ZB)/2
    channel = propagator(H, 1/999, 8/5)
    v = np.kron([10, 3-3j], [10, 3-3j])/118
    pair = (channel@np.outer(v, v.conj()).ravel()).reshape(4, 4)
    check(np.trace(pair), 1)
    f = np.array([[7, -1j], [1, -12-4j]])/13
    bilateral(apply(np.kron(f, f), pair), [.02045336736667, 2.00435906854605,
              2.00008915763034], 'one interval')
    H = -ZZ/2+2*(np.kron(X, I)+np.kron(I, X))/9
    start = np.ones((4, 4))/4
    f = (10*I+X)/11
    # Full precision from the independent rational intervals in heralded.py.
    # Truncation to 12 places consumed much of the 1e-12 floating allowance.
    for k, reset, expected in (
            (.999, True,  [.52571189263734976, 2.0111822059655398, 2.0058786186620046]),
            (.999, False, [.05194805464865048, 2.0535386508123112, 2.0027812287582130]),
            (.996, False, [.05161668792395707, 2.0070440800356611, 2.0003635920809121])):
        channel = propagator(H, 1/k-1, .25)
        pair = start
        for _ in range(8):
            pair = apply(np.kron(f, f), (channel@pair.ravel()).reshape(4, 4))
            if reset:
                pair += (1-np.trace(pair))*start
        pair = (propagator(H, 1/k-1, 1.25)@pair.ravel()).reshape(4, 4)
        if reset:
            check(np.trace(pair), 1)
        bilateral(pair, expected, f'eight filters k={k} reset={reset}')


if __name__ == "__main__":
    barriers()
    finite_filter_sequence()
    spin_envelope()
    driven_circuit()
