#!/usr/bin/env python3
"""Independent Fock-basis check of the deterministic qubit witness.

Use a direct Husimi generating function for the original covariance,
without a partial transpose or a beam splitter. Floating-point diagnostic.
"""

from math import sqrt


def inverse_det(a):
    """Gauss-Jordan on a real positive matrix, dimensions two and four."""
    n = len(a)
    w = [list(row)+[float(i==j) for j in range(n)] for i,row in enumerate(a)]
    det=1.0
    for i in range(n):
        diag=w[i][i]
        if diag<=0:
            raise ArithmeticError("nonpositive pivot")
        det *= diag
        w[i]=[x/diag for x in w[i]]
        for k in range(n):
            if k!=i:
                w[k]=[x-w[k][i]*y for x,y in zip(w[k],w[i])]
    return [row[n:] for row in w],det


def generator(cov):
    """Extract exp(sum |alpha|^2) <alpha|rho|alpha> = p0 exp(y^t H y/2)."""
    n = len(cov)
    d = [[cov[i][j]+.5*(i==j) for j in range(n)] for i in range(n)]
    inv,det=inverse_det(d)
    m=[[float(i==j)-inv[i][j] for j in range(n)] for i in range(n)]
    # y=(alpha_A*,alpha_A,alpha_B*,alpha_B), (q,p)=L y/sqrt(2).
    l=[[(1 if i%2==0 else (1j if j%2==0 else -1j))*(i//2==j//2)
        for j in range(n)] for i in range(n)]
    h=[[.5*sum(l[a][i]*m[a][b]*l[b][j] for a in range(n) for b in range(n))
        for j in range(n)] for i in range(n)]
    return 1/sqrt(det),h


def witness(d,p,l):
    """Construct the ordinary two-mode covariance, then read density entries."""
    m=p+d
    u,v=l.real,l.imag
    q=p+.5
    cov=[[q+u,v,m+u,-v],
         [v,q-u,v,u-m],
         [m+u,v,q+u,-v],
         [-v,u-m,-v,q-u]]
    p0,h=generator(cov)
    one,h1=generator([row[:2] for row in cov[:2]])
    p1=one*h1[0][1].real
    p10=p0*h[0][1].real
    p01=p0*h[2][3].real
    f00_11=p0*h[1][3].real
    p11=p0*(h[0][1]*h[2][3]+h[0][2]*h[1][3]+h[0][3]*h[1][2]).real
    # The reset circuit leaves only the 00,11 coherence. Its one-excitation
    # probabilities include all local numbers >=2 reset at the other lab.
    bell=f00_11-(p1-p11)
    penalty=p1-.5*(p10+p01)-p11
    predicted=d/((1-d)**2*sqrt((1+2*p+d)**2-4*abs(l)**2))
    if abs(bell-(predicted-penalty))>3e-13:
        raise ArithmeticError("Bell fidelity disagrees with Fock coefficients")
    if min(p10,p01,p11,p1-p11,penalty,7.5*m**3-penalty)<-3e-13:
        raise ArithmeticError("normal-ordered penalty bound")
    return bell


def main():
    count=0
    for d in (.001,.02,.1,.25,.35):
        for p in (.001,.01,.1,.5,1.0,2.0):
            for frac in (0,-.8,.4,.6+.3j,.2-.7j):
                l=p*frac
                # Physical covariance iff the smaller plus eigenvalue
                # is at least 1/(4*(.5-d)), by the uncertainty Schur test.
                if .5+2*p+d-2*abs(l)<1/(4*(.5-d)):
                    continue
                witness(d,p,l)
                m=p+d
                r=min(1.,1/(2*m),sqrt(d/(30*m**3)))
                if witness(r*d,r*p,r*l)<r*d/4-3e-13:
                    raise ArithmeticError("attenuation guarantee")
                count+=2
    print(f"Direct Fock-state witness checked on {count} Gaussian inputs.")


if __name__=="__main__":
    main()
