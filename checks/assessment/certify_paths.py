#!/usr/bin/env python3
"""Directed integer certificates for two explicit families, using no numeric library.
Fixed-point intervals enclose all operations. Bounds are for the written finite
formulae. Direct independent full matrix checks live in momentum.py and multiplet.py.
"""
from functools import lru_cache
from fractions import Fraction as Q
from math import isqrt, factorial
S=10**30

def up(x,y):
    return -((-x)//y)

class I:
    __slots__=('a','b')
    def __init__(self,a,b):
        assert isinstance(a,int) and isinstance(b,int) and a<=b
        self.a,self.b=a,b
    def __neg__(self):
        return I(-self.b,-self.a)
    def __add__(self,x):
        x=iv(x)
        return I(self.a+x.a,self.b+x.b)
    __radd__=__add__
    def __sub__(self,x):
        return self+(-iv(x))
    def __rsub__(self,x):
        return iv(x)+(-self)
    def __mul__(self,x):
        z=iv(x)
        c=[self.a*z.a,self.a*z.b,self.b*z.a,self.b*z.b]
        return I(min(c)//S,up(max(c),S))
    __rmul__=__mul__
    def __truediv__(self,x):
        z=iv(x)
        assert z.a>0 or z.b<0
        return self*I(S*S//z.b,up(S*S,z.a))
    def __rtruediv__(self,x):
        return iv(x)/self
    def __pow__(self,p):
        assert p>=0 and int(p)==p
        if p==0: return iv(1)
        if p==1: return self
        a=self**(p//2)
        return a*a if p%2==0 else a*a*self
    def __str__(self):
        q=S//10**11
        return '[%.11f, %.11f]' % ((self.a//q)/10**11,up(self.b,q)/10**11)
    def widen(self,z):
        return I(self.a-z,self.b+z)
    def sqrt(self):
        assert self.a>=0
        return I(isqrt(self.a*S),1+isqrt(self.b*S))

def iv(n):
    if isinstance(n,I): return n
    assert isinstance(n,(Q,int))
    return I((n.numerator*S)//n.denominator,up(n.numerator*S,n.denominator))

def atan_inv(n):
    f=lambda i: Q((-1)**i,(2*i+1)*n**(2*i+1))
    u=sum(f(i) for i in range(32))
    return I(iv(u).a,iv(u+f(32)).b)

PI=16*atan_inv(5)-4*atan_inv(239)
SQ2=iv(2).sqrt()
assert 3*S<PI.a<PI.b<4*S

@lru_cache(maxsize=32768)
def cospi(u):
    # Reduce by symmetry, then Taylor through degree 38 at |x|<=2.
    u=Q(u)%2
    if u>1: u=2-u
    if u>Q(1,2): return -cospi(1-u)
    x=PI*u
    v=iv(1)
    for i in range(19,0,-1):
        v=1-(x*x*v)/((2*i)*(2*i-1))
    return v.widen(up(S*2**40,factorial(40)))

def sinpi(u):
    return cospi(Q(1,2)-u)

def expneg(x):
    # Taylor with the Lagrange remainder on [0,1], then repeated squaring.
    x=iv(x)
    assert x.a>=0
    m=0
    while x.b>S:
        x=x/2
        m+=1
    v=iv(1)
    for i in range(29,0,-1):
        v=1-x*v/i
    v=v.widen(up(S,factorial(30)))
    for _ in range(m): v=v*v
    return v

def autocorr(N,d):
    assert 0<=d<N
    a=Q(1,N+1)
    return ((N-d)*cospi(d*a)+sinpi((d+1)*a)/sinpi(a))/(N+1)

def sumcos(N,d):
    R=N//4
    if d%N==0:
        return iv(R if ((R-1)*(d//N))%2==0 else -R)
    return sinpi(Q(R*d,N))/sinpi(Q(d,N))

def fourier(N,m,k,t):
    assert N%4==0 and 0<k<=1 and isinstance(k,Q) and isinstance(t,Q)
    A=D=G=iv(0)
    for d in range(1-N,N):
        r=autocorr(N,abs(d))/N
        b=r*sumcos(N,d)*expneg(PI*Q(d*d,8*m))
        A+=b
        D+=b if d%2==0 else -b
        G+=r*sumcos(N,d-2*m)*expneg(PI*(Q((d-2*m)**2,8*m)+Q(m,2)*(1/k**2-1)))
    E=(1-A-D)/2
    return 2*((A-E)*((1-t*t)/(1+t*t))+G*(2*t/(1+t*t))+E-D)

def paired(M,L,k,weights=None,ang=None):
    assert 0<k<=1 and isinstance(k,Q)
    L=iv(L)
    delta=PI/(k*L)
    mu=expneg(delta**2/2)
    def atten(y):
        return expneg(((L-y)**2+2*(1-k)*L*y)/2)
    X=(2*atten(L)+atten(L-delta)+atten(L+delta))/4
    w=weights if weights is not None else [1]*M
    assert len(w)==M and w==w[::-1]
    if ang is None:
        c=s=SQ2/2
    else:
        c,s=map(iv,ang)
        assert ang[0]**2+ang[1]**2==1
    Z=sum(t*t for t in w)
    return (mu*(w[0]**2+w[-1]**2)+sum(
        c*mu*(a*a+b*b)+s*X*(2*a*b) for a,b in zip(w,w[1:])))/Z

def upper_normalized_limit():
    # m=6C, K=sqrt(6 pi C). Lower bound on mass in |p|<K/2.
    # Set y=p/sqrt(2C). Upper endpoint squared is 3*pi/4.
    # The Taylor polynomial of degree 17 underestimates exp(-y^2).
    central=iv(3).sqrt()*sum((-3*PI/4)**j/(factorial(j)*(2*j+1)) for j in range(18))
    # For |p|>=3K/2, erfc(z)<=exp(-z^2)/(sqrt(pi)*z) < exp(-z^2).
    tail=expneg(27*PI/4)
    V=expneg(3*PI*Q(147,1000))
    assert central.a>9700*S//10000 and tail.b<S//10**8
    # S >= 2[(A-E)c + Gs + E-D]
    # Substitute E=(1-A-D)/2, c=63/65 and s=16/65.
    result=2*(central*Q(62,65)+iv(Q(1,65))+V*(central-tail)*Q(16,65)-tail*Q(66,65))
    assert result.a>2*S
    print('continuum m=6C, C^2(k^-2-1)<=.147, lower expression',result)
    return result

def main():
    for N,m,k,u,v,margin in [(24,3,970,2,7,2380),(32,4,970,1,4,8117),
            (48,4,950,2,9,2815),(64,4,950,7,30,4881),(96,5,940,1,6,1250),
            (192,6,935,1,8,193),(512,6,934,1,8,124)]:
        s=fourier(N,m,Q(k,1000),Q(u,v))
        assert s.a>(2*S+margin*S//100000)
        assert s.b-s.a<S//10**14
        print('Fourier 2 x',N,'k=%d/1000'%k,s)
    for M,L,k in [(2,7,993),(2,6,995),(3,6,990),(4,6,990),(10,5,986)]:
        s=paired(M,L,Q(k,1000))
        assert s.a>2*S
        print('uniform 2 x',2*M,'k=%d/1000'%k,'L=%d'%L,s)
    s=paired(3,6,Q(99,100),[4,5,4],(Q(4,5),Q(3,5)))
    assert s.a>203*S//100
    print('weighted 2 x 6, k=99/100, L=6',s)
    upper_normalized_limit()

if __name__=='__main__':
    main()
