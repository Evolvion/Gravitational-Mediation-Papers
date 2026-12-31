#!/usr/bin/env python3
"""Independent matrix-unit calculation in dimensionless time s=t*2|omega|.
The generator is built from commutators, without vectorization identities.
"""
import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize_scalar
I,X,Y,Z=np.eye(2),np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])
paulis=[X,Y,Z]
zz=np.kron(Z,Z)
g=np.kron(Z,I)+np.kron(I,Z)
YY=np.kron(Y,Y)
initial=np.ones(16)/4

def superop(x=.5,y=0.):
    H=-zz/2+x*np.kron(X,I)+y*np.kron(I,X)
    def comm(A,B):return A@B-B@A
    def derivative(r):return -1j*comm(H,r)-comm(g,comm(g,r))/4
    return np.column_stack([derivative(e.reshape(4,4)).ravel() for e in np.eye(16)])

def pt(r):
    return r.reshape(2,2,2,2).transpose(0,3,2,1).reshape(4,4)
def measures(r):
    assert max(abs(r.trace()-1),np.max(abs(r-r.conj().T)))<1.e-10
    assert np.min(np.linalg.eigvalsh(r))>=-1.e-10
    t=np.array([[np.trace(np.kron(a,b)@r).real for b in paulis] for a in paulis])
    vals=np.linalg.svd(t,compute_uv=False)
    m=np.sqrt(np.clip(np.linalg.eigvals(r@YY@r.conj()@YY).real,0,1))
    return max(0,-np.linalg.eigvalsh(pt(r))[0]),max(0,2*max(m)-sum(m)),2*np.linalg.norm(vals[:2]),np.linalg.norm(vals)

def evolve(pulses):
    v=initial
    for t,x,y in pulses:
        v=expm(t*superop(x,y))@v
    return v.reshape(4,4)

def main():
    report=lambda r:' '.join('%.11g'%a for a in measures(r))
    print("order N, concurrence, CHSH for traceless qubit axes, Frobenius norm")
    for t,h in [(.74746242798787,0.),(1.555,.5)]:
        r=evolve([(t,h,0.)])
        print('s =',t,'one-sided X coefficient',h,report(r))
        if h:
            assert .105<measures(r)[0]<.106
            vec=np.linalg.eigh(pt(r))[1][:,0]
            print('negative eigendirection',np.round(vec/vec[0],6))
    L=superop()
    for i in [0,1]:
        res=minimize_scalar(lambda t:-measures((expm(t*L)@initial).reshape(4,4))[i],
                            bounds=(1.,2.5),method='bounded',options={'xatol':1.e-11})
        print('one field numerical candidate %.9f'%res.x,report((expm(res.x*L)@initial).reshape(4,4)))
    pulse=evolve([(.95,.35,.31),(.95,.25,-.03),(.95,.55,-.51)])
    print('three intervals',report(pulse))
    n,c,s,_=measures(pulse)
    assert .11114209025<n<.11114209026 and .22852006388<c<.22852006389 and s<2

if __name__=='__main__':main()
