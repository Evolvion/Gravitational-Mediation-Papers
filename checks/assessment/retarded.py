#!/usr/bin/env python3
"""Independent Galerkin checks on neutral, axisymmetric nested shells.
Every computed maximum is restricted to a trial family. SciPy required.
"""
from math import *
import numpy as np
from scipy.linalg import eigh
from numpy.polynomial.legendre import legvander,leggauss
from scipy.optimize import minimize_scalar
from functools import lru_cache

@lru_cache(maxsize=32)
def gauss(n):
 return leggauss(n)
def interval(a,b,n):
 t,w=gauss(n)
 return (a+b)/2+(b-a)*t/2,(b-a)*w/2
def energies(s,t,L,a=1,b=1,n=90):
 # axial surface harmonics normalized in Coulomb energy
 fac=2*np.arange(L+1)+1
 f=np.sqrt(a*b)
 r,wt=interval(abs(a-b),min(t,a+b),n)
 gs=(wt*(1-r/t))@legvander((a*a+b*b-r*r)/(2*a*b),L)*fac/(2*f) if t>abs(a-b) else np.zeros(L+1)
 B=np.zeros((L+1,L+1))
 for blo,bhi,full in [(s-a,min(s+a,t-b),True),(max(s-a,t-b),min(s+a,t+b),False)]:
  if bhi<=blo:continue
  R,w=interval(blo,bhi,n)
  z=(s*s+a*a-R*R)/(2*s*a)
  u=(s*s+R*R-a*a)/(2*s*R)
  ra=R-b
  rb=R+b if full else t
  q,v=gauss(max(L+2,12))
  rv=(ra+rb)[:,None]/2+(rb-ra)[:,None]*q[None,:]/2
  c=(R[:,None]**2+b*b-rv**2)/(2*b*R[:,None])
  integ=(v[None,:]*(1-rv/t)*(rb-ra)[:,None]/2)
  vs=np.einsum('ijk,ij->ik',legvander(c,L),integ)
  B+=(legvander(z,L)*w[:,None]).T@(legvander(u,L)*vs)
 return B*fac[None,:]*fac[:,None]/(4*s*f),gs
def calc(s,t,L=18,F=1,n=65,emit=False):
 R=np.linspace(1.,.2,F) if isinstance(F,int) else F
 l=len(R)
 A=np.zeros((l,L+1,l,L+1))
 B=np.zeros_like(A)
 for i,a in enumerate(R):
  for j,b in enumerate(R):
   if j<i:continue
   cross,diag=energies(s,t,L,a,b,n)
   B[i,:,j]=cross
   B[j,:,i]=cross.T
   A[i,:,j]=A[j,:,i]=np.diag(diag)
 P=np.eye(l*(L+1))
 for i,r in enumerate(R):
  if i>0:P[0,(L+1)*i]=-sqrt(r)
 T=P[:,1:]
 N=P.shape[0]
 B=T.T@B.reshape(N,N)@T
 A=T.T@A.reshape(N,N)@T
 vals,vecs=eigh(B,A)
 if emit:
  # Rewrite in physical shell coefficients without the sqrt(radius) factor.
  coeff=(T@vecs[:,-1]).reshape(l,L+1)*np.sqrt(R)[:,None]
  ints=np.rint(coeff*10**7).astype(int)
  ints[0,0]=-sum(ints[1:,0])
  return ints.tolist()
 return max(-vals[0],vals[-1])

def main():
 print("s    large-hold    tau optimum (8-shell search)   lower estimate   fine check")
 for s in [2.0454,2.05,2.1,2.2,2.5,3.,3.5]:
  L=31 if s<2.1 else 18
  static=calc(s,s+2,L,1)
  sc=minimize_scalar(lambda t:-calc(s,t,min(L,20),8,56),
                     bounds=(max(.7,s-1.6),s+.15),method='bounded',
                     options={'xatol':3e-4})
  coarse=calc(s,sc.x,L,8,66)
  fine=calc(s,sc.x,L,8,105)
  print('%.4f %.9f  %.7f  %.9f  %.9f'%(s,static,sc.x,coarse,fine))
  assert abs(coarse-fine)<2e-8
 from shell_certificate import coeff,rad,spacing,hold,unit
 R=[v/unit for v in rad]
 m=calc(spacing/unit,hold/unit,len(coeff[0])-1,R,100)
 assert m>1/sqrt(2.)
 print('Certificate trial family leading value %.11f'%m)
 # A fixed supplied rational witness is checked by shell_certificate.py.
if __name__=='__main__':main()
