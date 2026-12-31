#!/usr/bin/env python3
"""Paper II, Appendix B. Uniform raw CHSH exclusion via rational enclosures.

Run with ordinary Python 3.10+ and assertions enabled. No external data,
packages, floating point, numerical optimizers, or sampled hypotheses.
All mesh refinements and Fourier bounds are checked in this file.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, factorial
from collections import Counter

Q = 10**24
U = F('0.148')
U1 = F('0.1479886')
TALLY = Counter()


def ceildiv(a,b):
    return -((-a)//b)


def down(x):
    return (x*Q)//1


def up(x):
    return -down(-x)


def root(x):
    r = isqrt(x.numerator*Q*Q//x.denominator)
    return F(r,Q), F(r+1,Q)


def atan_inv(n):
    v=sum(F((-1)**j,n**(2*j+1)*(2*j+1)) for j in range(24))
    return v,v+F(1,49*n**49)


l0,l1=atan_inv(5)
r0,r1=atan_inv(239)
PI0,PI1=16*l0-4*r1,16*l1-4*r0


@lru_cache(maxsize=2048)
def eneg(x):
    """Integer endpoints in units 1/Q. Taylor at x/2^j <= 1/2."""
    assert isinstance(x,(F,int)) and x>=0
    x=F(x)
    j=0
    while x>F(1,2):
        j+=1
        x/=2
    s=term=F(1)
    for k in range(1,23):
        term*=-x/k
        s+=term
    lo,hi=down(s-term*x/23),up(s)
    for k in range(j):
        lo,hi=lo*lo//Q,ceildiv(hi*hi,Q)
    assert 0<lo<=hi<=Q
    return lo,hi


def gaussian(h,n):
    """Cubic spline nodes. Midpoint indices j+1/2, plus n trailing zeros."""
    m=isqrt(36*n*n*h.denominator//h.numerator)+2
    assert (2*m-1)**2*h>=144*n*n
    a0=down(root(h/PI1)[0]/n)
    a1=up(root(h/PI0)[1]/n)
    # e^(-h (j+1/2)^2/n^2), successive ratios e^(-2h(j+1)/n^2)
    lo,hi=eneg(h/(4*n*n))
    b0,b1=eneg(2*h/(n*n))
    g0,g1=b0,b1
    half=[]
    error=0
    # Clear the denominator of 1+(1-2x)*h/(3 n^2) just once.
    w=n*n*h.denominator
    b=h.numerator
    den=6*w*w*Q
    for j in range(m):
        poly=6*w*w+b*(2*w-b*(2*j+1)**2)
        assert poly>0
        l=a0*lo*poly//den
        r=ceildiv(a1*hi*poly,den)
        assert 0<=l<=r
        half.append(l)
        error+=2*(r-l)
        lo,hi=lo*g0//Q,ceildiv(hi*g1,Q)
        g0,g1=g0*b0//Q,ceildiv(g1*b1,Q)
    assert error*10**13 < Q
    f=half[::-1]+half+[0]*n
    assert len(f)<=65536
    return f


@lru_cache(maxsize=256)
def nodes(h,n):
    return gaussian(h,n)


@lru_cache(maxsize=256)
def build(h,q,n,steps,u=U):
    """Choose positive node weights. The exact Gram test, not the
    convergence of this integer iteration, proves the result.
    """
    f=nodes(h,n)
    a,b=q.numerator**2,q.denominator**2
    p=a+b
    v=F(eneg(2*u*h)[1],Q)
    r2=4*a*b*v/(p*p)
    A=down(r2)
    z=[a*t-b*s for t,s in zip(f,[0]*n+f[:-n])]
    t=[max(1,(a*x+b*y)//p) for x,y in zip(f,[0]*n+f[:-n])]
    zz=[x*x//(p*p) for x in z]
    for _ in range(steps):
        mu=[y*f[j]//(y+t[j+n]) for j,y in enumerate(t[:-n])]
        nu=[0]*n+[x-y for x,y in zip(f,mu)]
        t=[max(1,isqrt(x+A*(y*y+s*s)//Q))
           for x,y,s in zip(zz,mu+[0]*n,nu)]
    scale=sum(t)
    Z=F(sum(ceildiv(scale*x*x,y) for x,y in zip(z,t)),Q*Q*p*p)
    W=F(sum(ceildiv(scale*v*v,t[j]+t[j+n]) for j,v in enumerate(f[:-n])),Q*Q)
    # O and D omit the factors r^2 and r. Floors cost < 1/Q per term.
    O=[2*scale*f[j]*f[j-n]*t[j]//(Q*(t[j]+t[j+n])*(t[j-n]+t[j]))
       for j in range(n,len(t)-n)]
    D=[scale*f[j]*(z[j]+z[j+n])//(Q*p*(t[j]+t[j+n]))
       for j in range(len(t)-n)]
    return Z,W,O,D,r2


@lru_cache(maxsize=8192)
def phase(y):
    """Approximate exp(i y). Absolute complex error < 4/Q."""
    assert isinstance(y,F) and 0<=y<=2
    c=s=F()
    w=F(1)
    for j in range(20):
        c+=w
        s+=w*y/(2*j+1)
        w*=-y*y/((2*j+1)*(2*j+2))
    assert 2**40*Q<factorial(40)
    return down(c),down(s)


class Spectrum:
    """A trigonometric sum times sinc(frequency/(2n))^4."""
    def __init__(self,x,n):
        self.x=x
        self.n=n
        m=len(x)
        assert 0<m<=16384
        self.moment=F(sum(abs(v)*(j-m//2)**2 for j,v in enumerate(x)),Q*n*n)
        d=[a-b for a,b in zip(x+[0],[0]+x)]
        e=[a-b for a,b in zip(d+[0],[0]+d)]
        self.tv=(sum(map(abs,x)),n*sum(map(abs,d)),n*n*sum(map(abs,e)))
        self.vals={}

    def tail(self,w):
        t,a,b=self.tv
        return (min(F(t),a/w,b/(w*w))+len(self.x))/Q

    def endpoint(self,w):
        if w in self.vals:
            return self.vals[w]
        c,s=phase(w/self.n)
        a=b=0
        for v in self.x:
            a,b=(a*c-b*s)//Q+v,(a*s+b*c)//Q
        # Horner: each step contributes <2/Q rounding and <=4/Q times
        # the norm of the exact partial sum. (1+4/Q)^m < 2.
        err=2*len(self.x)*(2+ceildiv(4*self.tv[0],Q))
        u=F(isqrt(a*a+b*b)+1+err,Q)
        self.vals[w]=u
        TALLY['endpoint bounds']+=1
        return u

    def bound(self,w,delta):
        b=self.tail(w)
        if w+delta>2*self.n:
            return b
        # Remove a unit phase centering the frequencies. The modulus of
        # linear interpolation is bounded by the larger endpoint modulus.
        v=max(self.endpoint(w),self.endpoint(w+delta))
        return min(b,v+delta**2*self.moment/8+F(len(self.x),Q))


def fourier(O,D,n,low,limit,den):
    """Uniform check on every real omega >= low, including the tail."""
    def good(o,d):
        return o+d*d/den<limit
    o,d=Spectrum(O,n),Spectrum(D,n)
    w=low
    delta=F(4)
    while True:
        if good(o.tail(2*w),d.tail(w)):
            return True
        if w>n or delta<F(1,32):
            return False
        if good(o.bound(2*w,2*delta),d.bound(w,delta)):
            w+=delta
            TALLY['frequency intervals']+=1
            delta=min(2*delta,F(8))
        else:
            delta/=2


def vertex(h,q,h0,h1,q0,q1,n,steps=6,u=U1):
    Z,W,O,D,r2=build(h,q,n,steps,u)
    Vboost=(q0+q1)**2/(4*q0*q1)
    r2*=Vboost
    assert F(eneg(2*u*h)[1],Q)*Vboost<=1
    e=F(3,8)*((h1-h0)/h0)**2+5*h*h/n**4+F(1,10**12)
    target=1-3*e
    den=target-2*r2*W
    limit=(target-Z)/r2-W
    if den<=0 or limit<=0:
        return False
    return fourier(O,D,n,2*h0,limit,den)


@lru_cache(maxsize=1024)
def triples(h,q,n,boost,cap,u=U):
    """Two adjacent edges with a non-diagonal metric, for h >= 21/4.

    All unnormalized masses use units 1/(p Q). R is the squared
    coherence factor in units 1/Q. A local phase-flip mixture can
    recover the requested coherence from the upward-rounded one.
    """
    f=nodes(h,n)
    m=(len(f)-n)//2
    assert (len(f)-n)%2==0 and m>=n
    a,b=q.numerator**2,q.denominator**2
    p=a+b
    R=up(F(4*a*b*eneg(2*u*h)[1],p*p*Q)*boost)
    assert 0<R*p*p<=4*a*b*Q
    sqrtR=isqrt(R*Q)+1
    base=6*p*sum(f[:max(0,m-2*n)])
    Z=Y=D=C1=C2=0
    O=[0]*(3*n)
    # A central pair and up to two outer pairs per residue modulo n.
    # The same fractions are subtracted and re-added (no approximation).
    def pair_list():
        for i in range(n):
            l,r=f[m-n+i],f[m+i]
            x=f[m-2*n+i] if m-2*n+i>=0 else 0
            y=f[m+n+i] if m+n+i<2*m else 0
            dl,dr=(isqrt(l*x)+49)//50,(isqrt(r*y)+49)//50
            yield i+n,l-dl,r-dr
            if x:
                yield i,x,dl
            if y:
                yield i+2*n,dr,y
    paired=0
    for i,l,r in pair_list():
        paired+=l+r
        assert l>0 and r>0
        x,y=p*l,p*r
        s,t,z=a*l,b*r,a*r-b*l
        # c, d and alpha can be chosen freely subject to positivity.
        # Tz encloses s+t+z^2/c from below, Tz+1 from above.
        c=abs(z)+abs(z)*R*min(l,r)//(2*Q*max(l,r))
        T=s+t+c
        zz=z*z//c if c else 0
        Tz=s+t+zz
        d=min((t+c)*x//y,(s+c)*y//x,isqrt(cap*cap*s*t)//10000)
        det=s*t-d*d
        delta=det+c*T
        assert det>0 and delta==(s+c)*(t+c)-d*d
        # The two transverse solutions have numerators h1,h2 and v1,-v2.
        h1,h2=(t+c)*x-d*y,(s+c)*y-d*x
        v1,v2=(t+c)*x+d*y,(s+c)*y+d*x
        assert min(h1,h2,v1,v2)>=0
        W=h1*x+h2*y
        alpha=max(Q,isqrt((Q*Q*Tz*delta+Q*R*W)//(T*delta)))
        base+=ceildiv((alpha*alpha*T+Q*Q*(Tz+1))*delta+Q*R*W,Q*alpha*delta)
        Z+=Q*(Tz-2*d)//alpha
        Y+=ceildiv(R*((v1*x+v2*y)*delta+2*c*v1*v2),alpha*delta*delta)
        D+=ceildiv(sqrtR*(abs(x*delta+(z-c)*v1)+abs(y*delta-(z+c)*v2)),alpha*delta)
        if c:
            C1+=Q*(c+abs(z))**2*det//(c*alpha*(det+c*(s if z>=0 else t)))
        C2+=4*Q*det//(alpha*(s+t+2*d))
        # One unit 1/Q per term of this spectrum is charged by Spectrum.
        O[i]=(2*((alpha*alpha-Q*Q)*d*delta*delta+R*Q*c*h1*h2)
                 //(p*Q*alpha*delta*delta))
    assert paired+2*sum(f[:max(0,m-2*n)])==sum(f)
    assert C1>0 and C2>0
    return tuple(F(x,p*Q) for x in (base,Z,Y,D,C1,C2))+(O,)


def block_vertex(h,q,h0,h1,q0,q1,n,u=U):
    cap=8000 if h0<F(13,2) else (9998 if h0>=9 and h1<=11 else 9500)
    boost=(q0+q1)**2/(4*q0*q1)
    base,Z,Y,D,C1,C2,O=triples(h,q,n,boost,cap,u)
    e=F(3,8)*((h1-h0)/h0)**2+5*h*h/n**4+F(1,10**12)
    A=2-3*e-base
    # Allocate projection gain between the first and second shift.
    allowance=F(0)
    # The oscillatory cost affects BOTH coefficients of the rotated
    # axis pair. Charge its full envelope to the transverse coefficient.
    envelope=F(sum(map(abs,O))+len(O),Q)
    for k in range(1,20):
        eta=F(k,20)
        B=Z-Y/(1-eta)-envelope
        if B>0:
            allowance=max(allowance,eta-D*D/(C1*B))
    if A<=0 or allowance<=0:
        return False
    limit=4*A*C2*allowance
    spec=Spectrum(O,n)
    w=4*h0
    delta=F(4)
    while True:
        if spec.tail(w)**2<limit:
            return True
        if w>2*n or delta<F(1,32):
            return False
        if spec.bound(w,delta)**2<limit:
            w+=delta
            TALLY['frequency intervals']+=1
            delta=min(2*delta,F(8))
        else:
            delta/=2


def central(h0,h1,q0,q1):
    if F(37,4)<=h0 and h1<=F(21,2) and q1<=F(17,16):
        return True
    assert h1<=F(37,4) or h0>=F(21,2) or q0>=F(17,16)
    return False


def cell(h0,h1,q0,q1,n=96,steps=6):
    assert 0<h0<h1 and 1<=q0<q1
    u=U if central(h0,h1,q0,q1) else U1
    for q in (q0,q1):
        for h in (h0,h1):
            if h0>=F(21,4) and (h0>=6 or q1<=F(3,2)):
                ok=block_vertex(h,q,h0,h1,q0,q1,n,u)
            else:
                ok=vertex(h,q,h0,h1,q0,q1,n,steps,u)
            if not ok:
                return False
    return True


def cover(h0,h1,q0,q1,n,depth=0):
    steps=6
    if h0>=9 and h1<=11:
        m=abs(h0-F('9.87')) if h0>F('9.87') else max(0,F('9.87')-h1)
        size=m*m+100*(q0-1)**2
        n=192 if size>1 else 320 if size>F('.2') else 512 if size>F('.05') else 768 if size>F('.02') else 1536
    # A heuristic chooses the initial refinement near the narrow margin.
    # It never accepts a rectangle. All leaves still run all four tests.
    wide=False
    if 9<=h0 and h1<=11:
        wide=F(1,100)*(h1-h0)**2+F(1,100)*(q1-q0)**2>F(16,10**7)+size*F(1,5000)
    if not wide and cell(h0,h1,q0,q1,n,steps):
        TALLY['rectangles']+=1
        TALLY['central']+=int(central(h0,h1,q0,q1))
        TALLY['resolution',n]+=1
        TALLY['vertices']+=4
        return 1
    assert depth<21, (h0,h1,q0,q1)
    # Choose which direction to bisect. Both children are always proved.
    if h0>=F(21,4):
        w=F(1)
        r=(2*q0/(1+q0*q0))**2*F(eneg(2*U*h0)[1],Q)
    else:
        _,w,_,_,r=build(h0,q0,n,steps)
    if 5*((h1-h0)/h0)**2 >= r*w*(q1-q0)**2/(q0*q1):
        m=(h0+h1)/2
        return cover(h0,m,q0,q1,n,depth+1)+cover(m,h1,q0,q1,n,depth+1)
    m=(q0+q1)/2
    return cover(h0,h1,q0,m,n,depth+1)+cover(h0,h1,m,q1,n,depth+1)


def middle():
    H=[F(5,3),*map(F,[2,3,4,5]),F(21,4),F(6),F(13,2),*map(F,[7,8,9]),
       F('9.25'),F('9.5'),F('9.75'),F('9.875'),F(10),F('10.5'),*map(F,[11,12,14,16,19,23,25])]
    p=[F(q) for q in ('1','1.0625','1.125','1.25','1.5','2','3','5','7','10')]
    for a,b in zip(H,H[1:]):
        n=64 if b<=4 else 96 if b<=7 else 160 if a>=8 and b<=12 else 128
        info='adaptive' if a>=9 and b<=11 else str(n)
        counts=[cover(a,b,x,y,n) for x,y in zip(p,p[1:])]
        print(f"  h in [{a},{b}]    n={info:<8}  rectangles={sum(counts):4}    {counts}",flush=True)
    assert TALLY['rectangles']*4==TALLY['vertices'] and TALLY['central']>0
    print('Central rectangles at u =',U,':',TALLY['central'])
    print('Exterior rectangles at u =',U1,':',TALLY['rectangles']-TALLY['central'])
    print('Rectangles per resolution:',sorted((k[1],v) for k,v in TALLY.items() if isinstance(k,tuple)))
    print('Accepted cover:',TALLY['rectangles'],'rectangles,',TALLY['vertices'],'corners')
    print('Fourier work including refinements:',TALLY['frequency intervals'],'intervals,',TALLY['endpoint bounds'],'endpoint bounds')


def edges():
    """Scalar checks for the two unbounded pieces and short interactions."""
    u=U1
    assert F(7,48)<=u
    assert 3*eneg(F(7,6))[1]<Q
    for h in (F(7,6),F(5,3)):
        assert F(Q,eneg((1-2*u)*h)[0])+4*F(eneg(h)[1],Q)<4
    h=F(25)
    lam=2*u-F(1,4)
    assert lam>F(1,2*h)
    long=F(Q,eneg(lam*h)[1])*(PI0-8/h)/root(PI1*h)[1]
    assert long>F('1.004')
    assert eneg(h)[1]+eneg(h/4)[1]<Q//250
    assert 2*eneg(2*u*h)[1]<Q//100
    assert F('.004')*F('.99')>F('.004')**2
    x=F('.98')
    assert F(99,101)>x and 1-x*x<F('.04')
    assert eneg(F(5,3))[1]*100<19*Q
    worst=F(2)
    for i in range(50,750):
        l,r=F(i,30),F(i+1,30)
        t=(3*l/2+1-root(l*l/4+3*l+1)[1])/(2*l)
        assert 0<t<F(1,2)
        low=F(Q,eneg(lam*l)[1])/root(1+r/2)[1]/(1-x*x*t)
        worst=min(worst,low)
        if i<90:
            assert low>F('1.06')
    assert worst>F('1.053')
    assert F('.06')*F('.92')>F('.23')**2
    assert eneg(F(3))[1]*20<Q
    assert F('.053')*F('.92')>F('.09')**2
    # Spline tail 2/sqrt(pi) int_6^infty (1+2x^2)e^-x^2 dx.
    assert 2*F(eneg(F(36))[1],Q)*(6+F(1,6))<F(1,10**14)
    print("Short, long and imbalanced ranges passed. J/v > 1.004 and 1.053 respectively in the last two.")



if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Assertions required. Run without -O.")
    print("Uniform raw CHSH exclusion at u =",U)
    edges()
    middle()
    print("Certified all h > 0, C >= 1 and path probabilities.")
