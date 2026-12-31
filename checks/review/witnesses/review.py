"""Independent matrix checks. Run with Python 3 and NumPy, without -O."""
import itertools
from math import cos, exp, pi, sin, sqrt
import numpy as np

I, X, Y, Z = (np.array(m, complex) for m in (
    [[1, 0], [0, 1]], [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]))
K = np.kron
XX, YY, ZZ = (K(v, v) for v in (X, Y, Z))
spins = np.array([K(a, b) for a in (X, Y, Z) for b in (X, Y, Z)])
signs = np.array(list(itertools.product((1, -1), repeat=2)))
rng = np.random.default_rng(427653)
BELL = np.array([[1, 0, 0, 1], [1, 0, 0, -1],
                 [0, 1, 1, 0], [0, 1, -1, 0]], complex) / sqrt(2)
HAD = (X + Z) / sqrt(2)


def near(x, y, tol=1e-10):
    if not np.allclose(x, y, rtol=tol, atol=tol):
        raise AssertionError((x, y))


def outer(v):
    return np.outer(v, np.conj(v))


def push(rho, f):
    return f @ rho @ f.conj().T


def mean(rho, obs):
    out = np.trace(rho @ obs)
    assert abs(out.imag) < 1e-9
    return out.real


def filtered(rho, f):
    rho = push(rho, f)
    prob = np.trace(rho).real
    return rho / prob, prob


def valid(rho):
    near(rho, rho.conj().T)
    near(np.trace(rho), 1)
    assert np.linalg.eigvalsh(rho)[0] > -1e-10


def neg(rho):
    pt = rho.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)
    return -np.minimum(np.linalg.eigvalsh(pt), 0).sum()


def corr(rho):
    return np.einsum("ij,kji->k", rho, spins).real.reshape(3, 3)


def chsh(A, B):
    return K(A[0], B[0] + B[1]) + K(A[1], B[0] - B[1])


def experiment(k=.999, j=40, p=1/6, r=1/6, direction=(1, 1), C=1):
    L = sqrt(pi*j/k)
    x, y = np.meshgrid([0, L], [0, L+L/(2*j), L-L/(2*j)], indexing="ij")
    x, y = x.ravel(), y.ravel()
    dx, dy = (z[:, None] - z for z in (x, y))
    phase = np.exp(1j*k*x*y)
    initial = K(np.sqrt([p, 1-p]), np.sqrt([r, (1-r)/2, (1-r)/2]))
    rho = outer(initial*phase)*np.exp(-C*(dx**2+dy**2+2*k*dx*dy)/2)
    zero, plus, minus = np.eye(3)
    v, u = (plus+minus)/sqrt(2), (plus-minus)/sqrt(2)
    read = np.column_stack((zero, v))
    c, s = direction / np.linalg.norm(direction)
    B = tuple(push(-c*Z+sgn*s*X, read) - outer(u) for sgn in (1, -1))
    for b in B:
        near(b @ b, np.eye(3))
    valid(rho)
    return rho, (Z, X), B, (x, y), initial


def bell_trials():
    for args, expected in [
        ((), 2.03062307307018),
        ((.9981, 43, 1/8, 1/8, (868, 765)), 2.00263066161995),
        ((.998, 43, 9/80, 1/8, (868, 765)), 2.00004816795109),
    ]:
        rho, A, B, _, _ = experiment(*args)
        score = mean(rho, chsh(A, B))
        near(score, expected)
        print("2 x 3", args or "nominal", "CHSH", f"{score:.14f}")
        if args:
            continue
        near(mean(rho, K(I, B[0])), -.6958076267370825)
        for efficiency, direction in [(.97654, -1), (.97655, 1)]:
            observed = lambda ops: tuple(efficiency*o-(1-efficiency)*np.eye(len(o)) for o in ops)
            assert direction*(mean(rho, chsh(observed(A), observed(B)))-2) > 0
        # Apply local uniform dephasing and a real, adversarial attenuation
        # of all relevant phase quadratures to check the analytic bound.
        x, y = experiment()[3]
        deph = (.995**(x[:, None] != x))*(.995**(y[:, None] != y))
        bad_phase = cos(.03)*np.ones((6, 6)) + (1-cos(.03))*np.eye(6)
        degraded = rho*deph*bad_phase
        valid(degraded)
        assert mean(degraded, chsh(A, B))-.008 > 2.01159
    for C in (1, 1.5, 2, 10, 100):
        j = int(40*C)
        rho, A, B, *_ = experiment(1-1/(25*C*j), j, C=C)
        assert mean(rho, chsh(A, B)) > 2.03057


def kernel(A, B, d, c):
    """Time integrated log propagator from differences of Z eigenvalues."""
    diff = signs[:, None] - signs[None, :]
    diag = signs.prod(axis=1)
    G = 2*np.array([[A, d], [d, B]])
    return .5j*c*(diag[:, None]-diag) - np.einsum("abi,ij,abj->ab", diff, G, diff)/8


def state(A, B, d, c):
    return np.exp(kernel(A, B, d, c))/4


def normalize(rho):
    """Equalize complementary populations in the Hadamard basis."""
    v = push(rho, K(HAD, HAD)).diagonal().real
    sa, sb = .5*np.log(v[::-1][:2]/v[:2])
    def boost(t):
        values = np.exp(np.array([t, -t])/2 - abs(t)/2)
        return HAD @ np.diag(values) @ HAD
    return filtered(rho, K(boost((sa+sb)/2), boost((sa-sb)/2)))


def peak(c, herald):
    if c == 0:
        return 0.
    rho = state(c, c, c, c)
    return neg(normalize(rho)[0] if herald else rho)


def complex_gaussian(n):
    return rng.normal(size=n)+1j*rng.normal(size=n)


def matrix_trials():
    for c, expected, herald in [(.7474624279878782, .0812896480701522, False),
                                (.529214367206855, .09239880417361, True)]:
        near(peak(c, herald), expected, 1e-13)
        print("peak", "heralded" if herald else "raw", f"{peak(c, herald):.14f}")
        if herald:
            prob = normalize(state(c, c, c, c))[1]
            assert .37257 < prob < .37258
            print("herald probability", prob)
    fixed = [neg(normalize(state(a, b, .2, .2))[0]) for a, b in ((.2, .2), (.4, .1))]
    assert fixed[1] > fixed[0]
    print("filtered, fixed geometric mean", fixed)
    max_filtered, max_raw, max_norm = 0., 0., 0.
    for i in range(1200):
        m = np.exp(rng.uniform(-6, 2))
        u = rng.uniform(-.999, .999) if i % 4 else 0
        A, B = m*(1+u), m*(1-u)
        z = sqrt(A*B)
        d = z*rng.choice([-1, 1])*([1, 0, 1-1e-9, rng.uniform()][i % 4])
        c = z if i % 3 else z*rng.uniform()
        rho = state(A, B, d, c)
        norm, _ = normalize(rho)
        valid(norm)
        for axis in (X, Y, Z):
            near(mean(norm, K(axis, I)), 0, 1e-8)
            near(mean(norm, K(I, axis)), 0, 1e-8)
        f, g = (complex_gaussian((2, 2)) for _ in range(2))
        a, b = (complex_gaussian(2) for _ in range(2))
        prep = K(np.diag(a), np.diag(b))
        initial, _ = filtered(rho, prep)
        post, _ = filtered(initial, K(f, g))
        assert neg(initial) <= peak(c, False)+1e-9
        assert neg(post) <= neg(norm)+1e-9
        assert neg(norm) <= (peak(m, True) if m <= 1.4 else .09)+1e-9
        for output in (norm, post, initial):
            fro = np.linalg.norm(corr(output))
            assert fro < 1+1e-9
            max_norm = max(max_norm, fro)
        max_raw = max(max_raw, neg(initial))
        max_filtered = max(max_filtered, neg(norm))
    print("1200 stress cases, maxima raw/normal/Frobenius", max_raw, max_filtered, max_norm)


def witness_trials():
    def W(t):
        return t*K(X, I)+(1-t)*K(I, X)-sqrt(t*(1-t))*(K(Y, Z)+K(Z, Y))
    root = np.ones(4)/2
    C, S = cos(pi/8), sin(pi/8)
    for sign in (-1, 1):
        m = (C*np.eye(4)+sign*S*ZZ)/sqrt(2)
        P = (I+X)/2+1j*sign*(I-X)/2
        out, prob = filtered(outer(root), K(P, I) @ m)
        near(prob, .5)
        near(mean(out, W(.5)), sqrt(2))
        out, prob = filtered(outer(root), (C*np.eye(4)+1j*sign*S*ZZ)/sqrt(2))
        near(prob, .5)
        near(mean(out, W(.5)), sqrt(2) if sign > 0 else 0)
    for i in range(2000):
        if i % 2:
            amplitudes = rng.normal(size=4)*np.exp(1j*signs @ rng.normal(size=2))
        else:
            amplitudes = complex_gaussian(4)
        ket = amplitudes / np.linalg.norm(amplitudes)
        a, b, c, d = ket
        t = rng.uniform()
        P = abs(a)**2+abs(d)**2
        J = (a*d*np.conj(b*c)).imag
        val = mean(outer(ket), W(t))
        assert val**2 <= 4*P*(1-P)+32*sqrt(t*(1-t))*J+1e-12
        if i % 2:
            assert abs(val) <= 1+1e-12
        near(np.linalg.norm(W(t), ord=2), sqrt(1+4*t*(1-t)))
    # Reconstruct the Gaussian integral from the completed square and
    # compare all sixteen entries with the direct time-integrated generator.
    for i in range(200):
        A, B = np.exp(rng.uniform(-3, 2, size=2))
        z = sqrt(A*B)
        d = z*rng.choice([-1, 1])*(1 if i % 2 else rng.uniform())
        c = z*(1 if i % 3 else rng.uniform())
        G = 2*np.array([[A, d], [d, B]])
        M = c/2*np.array([[d/B, 1], [1, d/A]])
        def rootgram(m):
            vals, vecs = np.linalg.eigh(m)
            assert min(vals) > -1e-12
            return np.diag(np.sqrt(np.maximum(0, vals))) @ vecs.T
        plus, minus = rootgram(G+4*M), rootgram(G-4*M)
        U = np.vstack((plus, minus))/2
        V = np.vstack((plus, -minus)).T/4
        exact = kernel(A, B, d, c)
        for j, k in itertools.product(range(4), repeat=2):
            v, w = signs[j], signs[k]
            t = (v-w) @ V
            got = -np.linalg.norm(U@(v-w))**2/8-t@t/2+1j*t@U@(v+w)/2
            near(got, exact[j, k])
    print("weighted witness, two counterexamples and Gaussian completions passed")


def active_controls():
    # Pull a full-rank Bell-diagonal normalized state back to the physical
    # frame. Push its physical derivative forward with the frozen filters.
    # No Lorentz generators are used to compute this derivative.
    def rand_filter():
        left, _, right = np.linalg.svd(complex_gaussian((2, 2)))
        scale = np.exp(rng.uniform(0, 1))
        return left @ np.diag([scale, 1/scale]) @ right
    def vectors(f, g):
        q = sqrt(g)*f @ Z @ np.linalg.inv(f)
        arr = np.array([np.trace(q @ s)/2 for s in (X, Y, Z)])
        return arr.real, arr.imag
    count, min_Q = 0, np.inf
    for i in range(300):
        weights = rng.dirichlet(np.ones(4))
        if i % 2:
            # Intersect a line from I/4 to a pure Bell state with ||T||=1.
            weights = np.full(4, (1-1/sqrt(3))/4)
            weights[i % 4] += 1/sqrt(3)
        rho = BELL.T @ np.diag(weights) @ BELL
        t = corr(rho).diagonal()
        f, g = rand_filter(), rand_filter()
        fg = K(f, g)
        physical = push(rho, np.linalg.inv(fg))
        gA, gB = np.exp(rng.uniform(-2, 2, size=2))
        if i % 11 == 0:
            gB = 0
        z = sqrt(gA*gB)
        x, u = vectors(f, gA)
        y, v = vectors(g, gB)
        h, w = rng.uniform(-1, 1, size=2)
        for h, w in [(h, w), *itertools.product((-1, 1), repeat=2)]:
            # kernel takes c=-2 omega, d=gAB/2, A=gA/2, B=gB/2.
            derivative = kernel(gA/2, gB/2, h*z/2, -w*z/2)*physical
            out = push(derivative, fg)
            lhs = 2*mean(out, 2*rho-np.eye(4))
            k = np.dot(t, t)-t*t
            a = np.roll(t, 1)*np.roll(t, -1)
            Q = k @ (x*x+y*y+u*u+v*v) - 2*a@(2*h*x*y-w*(x*v+u*y))
            rhs = (np.dot(t,t)-1)*(u@u+v@v)/2 - Q/2
            near(lhs, rhs, 5e-10)
            assert Q >= -1e-10
            if i % 2:
                assert lhs < 1e-9
            min_Q = min(min_Q, Q)
            count += 1
    print(count, "frozen derivatives, minimum Q", min_Q)


def memory_bound():
    # Check the compensation and the attainable trace-norm derivative on
    # the transformed space without assuming the input is a physical PPT.
    def pt(m):
        return m.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)
    for i in range(180):
        a, b = np.exp(rng.uniform(-3, 2, size=2))
        g = sqrt(a*b)*rng.choice([-1, 1])*(1 if i % 3 else rng.uniform())
        w = rng.choice([-1, 1])*sqrt(a*b)*rng.uniform(.1, 2)
        ell, vec = np.linalg.eigh([[b, abs(w)], [abs(w), a]])
        ell, (u, v) = ell[-1], abs(vec[:, -1])
        q = max(0, g*g+w*w-a*b)/ell
        M = np.array([[a, -g-1j*w], [-g+1j*w, b]])
        d = sqrt(q)*np.array([u, -1j*np.sign(w)*v])
        assert np.linalg.eigvalsh(M+outer(d))[0] > -1e-10
        jump = d[0]*K(Z, I)+d[1]*K(I, Z)
        near(jump.conj().T @ jump, q*np.eye(4))
        if w*w <= a*b:
            assert 2*q <= abs(w)+1e-12
        z = g/ell
        vector = np.sqrt((1+signs.prod(axis=1)*z)/4)
        rho = outer(vector)
        sub = np.eye(4)-rho
        derivative = pt(pt(rho)*kernel(2*a, 2*b, 2*g, -2*w))
        rate = -2*np.minimum(np.linalg.eigvalsh(sub @ derivative @ sub), 0).sum()
        near(rate, 2*q)
    print("180 transposed norm compensators and sharp derivatives passed")


def jump_and_copies():
    mass = np.sqrt([[2, 100], [1, 101], [1, 101], [0, 102]])
    base = np.exp((mass @ mass.T-102)/6)/4
    valid(base)
    f = np.array([[12, -9], [0, 4]])/16
    assert np.linalg.norm(f, 2) <= 1
    U = (3*X-Z)/sqrt(10)
    bell = chsh((U, Y), ((3*U+2*Y)/sqrt(13), (3*U-2*Y)/sqrt(13)))
    def trial(rho):
        out, prob = filtered(rho, K(f,f))
        return prob, mean(out, bell)
    print("jump probability and CHSH", trial(base))
    near(trial(base), (.00488902072, 2.10121858553), 1e-11)
    vals = []
    for dx, dy, dz, dr in itertools.product((-.00037, .00037), repeat=4):
        # The enclosing box includes unphysical corners. Both objectives
        # are affine or linear fractional with positive denominator.
        eps = np.array([[0, dx, dx, dy], [dx, 0, dr, dz],
                        [dx, dr, 0, dz], [dy, dz, dz, 0]]) / 4
        vals.append(trial(base+eps))
    ps, bs = np.array(vals).T
    assert min(ps) > .00467 and max(ps) < .00511 and min(bs) > 2.04
    print("jump box", min(ps), max(ps), min(bs))
    # Independent check of the jump outward derivative.
    F = np.array([[5, 5], [3-4j, 5]])
    J = K(F,F) @ np.diag([7,5,5,1]) @ np.linalg.inv(K(F,F))
    rho = BELL.T @ np.diag([12,1,4,1]) @ BELL/18
    near(mean(push(rho,J), 2*rho-np.eye(4)), 128/81)
    # Twirled eigenvalues from diagonal correlations of the original peak.
    c = .7474624279878782
    vals = np.linalg.eigvalsh(corr(state(c,c,c,c)))
    twirled = (np.eye(4)+vals[0]*XX+vals[1]*YY+vals[2]*ZZ)/4
    probs = np.linalg.eigvalsh(twirled)
    assert probs[0] < 1e-10
    pair = BELL.T @ np.diag(probs[[3,0,1,2]]) @ BELL
    copies = K(pair,K(pair,pair))
    # Explicit binary permutation for the bilateral CNOT gates.
    old = np.arange(64)
    new = old ^ ((old >> 4) * 5)
    after = copies[np.ix_(new, new)]
    accepted = sum(after[np.ix_(ids, ids)] for j in (0,3) for k in (0,3)
                   for ids in [np.arange(4)*16+4*j+k])
    prob = np.trace(accepted).real
    beta = mean(accepted/prob, chsh((X,Y), ((X-Y)/sqrt(2),(X+Y)/sqrt(2))))
    assert .26982 < prob < .26983 and 2.05893 < beta < 2.05894
    print("three-copy probability and CHSH", prob, beta)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    bell_trials()
    witness_trials()
    matrix_trials()
    active_controls()
    memory_bound()
    jump_and_copies()
