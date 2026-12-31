"""Independent quadrature of the rigid, uniformly thick plates. NumPy + SciPy.
This diagnostic samples a continuous gravitational kernel. The rigorous
lower bound in rigid-disks.md does not use a numerical integral.
"""
from math import pi
import numpy as np
from scipy.special import j0, jv, roots_legendre
from review import experiment, outer, valid, mean, chsh, near


def calculate(bound, order):
    # Units chosen so that a=M=G_N=hbar=1. The planar form factor is
    # 6 integral_0^1 dr r (1-r²)² J0(Qr) = 48 J3(Q) / Q³.
    w, d = 1/40000, 1/4000
    _, A, B, (x, y), initial = experiment()
    length = .05 / max(y)
    nodes, weights = roots_legendre(order)
    Q = (np.arange(bound)[:, None]+(1+nodes)/2).ravel()
    weight = np.tile(weights/2, bound)*(48*jv(3, Q)/Q**3)**2
    z = Q*w
    # Average e^(-Q |h-h'|) over two independent uniform heights.
    self_avg = 2*(z+np.expm1(-z))/z**2
    small = z < .001
    v = z[small]
    self_avg[small] = 1-v/3+v**2/12-v**3/60+v**4/360
    cross_avg = np.exp(-(d-w)*Q)*(np.expm1(-z)/z)**2
    norm = np.sum(weight*self_avg*Q**2)/2
    overlap = np.sum(weight*cross_avg*Q**2)/(2*norm)
    time = 1/(norm*length**2)
    def energy_loss(dx, vertical):
        return time*np.sum(weight*vertical*(1-j0(Q*dx*length)))
    def cross(a, b):
        return (energy_loss(a, cross_avg)+energy_loss(b, cross_avg)
                -energy_loss(a-b, cross_avg))
    phase = np.array([cross(a, b) for a,b in zip(x,y)])
    rho = outer(initial*np.exp(1j*phase))
    for j in range(6):
        for k in range(6):
            exponent = (energy_loss(x[j]-x[k], self_avg)
                        +energy_loss(y[j]-y[k], self_avg)
                        +phase[j]+phase[k]-cross(x[j], y[k])-cross(x[k], y[j]))
            rho[j,k] *= np.exp(-exponent)
    valid(rho)
    beta = mean(rho, chsh(A, B))
    assert overlap >= .999 and time < 17196
    assert abs(phase[4]-phase[5]-pi) < .015724 and beta > 2.03048
    return np.array([overlap, time, phase[4]-phase[5], beta])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for bound, order in [(500, 8), (1200, 12)]:
        result = calculate(bound, order)
        print(f"Q<{bound}, order {order}: k={result[0]:.10f}, "
              f"T={result[1]:.6f}, close phase={result[2]:.10f}, beta={result[3]:.10f}")
        if bound == 500:
            coarse = result
        else:
            near(result, coarse, 1e-7)
