#!/usr/bin/env python3
"""Unequal fixed-mass balls and path-diameter resource estimates.
Only the root search uses floats. Each bracket has separate integer interval tests.
"""
from math import sqrt,pi,exp,expm1,ceil,log
from fractions import Fraction as Q
from certify_paths import I,iv,S,SQ2

def signed(A):
    if A.a>0: return 1
    if A.b<0: return -1
    raise ArithmeticError(str(A))

def mobius(g,r,interval):
    # a=1, b=r, gap g. u and v are the two fixed-point coordinates.
    d=1+r+g
    root=lambda x:x.sqrt() if interval else sqrt(x)
    w=root(((d*d-1-r*r)**2)-4*r*r)
    u=2*d/(d*d+1-r*r+w)
    v=2*r*d/(d*d+r*r-1+w)
    return u,v,root(u*v)

def unequal(g,r,interval=False):
    a=iv(1) if interval else 1.
    k=SQ2/2 if interval else sqrt(.5)
    u,v,t=mobius(g,r,interval)
    if interval:
        assert (t-k).a>0 and (k-t**3).a>0
        assert u.a>0 and v.a>0 and t.a>0 and max(u.b,v.b,t.b)<S
    else:
        if t<=k:return -1.
        if k<=t**3:return 1.
    u2,v2,q=u*u,v*v,t**4
    x=y=z=a
    A=B=C=a*0
    if interval:
        n=0
        while True:
            denom=iv(Q(1,2))-t*t*z
            A+=k*x/denom
            B+=k*y/denom
            C+=t*z/denom
            x,y,z=x*u2,y*v2,z*q
            n+=1
            if max(x.b,y.b,z.b)<S//10**19:
                break
            assert n<5000
        den=iv(Q(1,2))-t*t*z
        assert den.a>0
        A+=I(0,(k*x/den/(1-u2)).b)
        B+=I(0,(k*y/den/(1-v2)).b)
        C+=I(0,(t*z/den/(1-q)).b)
        return A*B-C*C
    n=ceil(-42/log(max(u2,v2,q)))
    for i in range(n):
        denom=.5-t*t*z
        A+=k*x/denom
        B+=k*y/denom
        C+=t*z/denom
        x,y,z=x*u2,y*v2,z*q
    return A*B-C*C

def equal(g,k,interval=False):
    # Also covers the mirror limit by taking k=1/2 and twice the gap.
    s=2+g
    u=2/(s+((s*s-4).sqrt() if interval else sqrt(s*s-4)))
    q=u*u
    r=q
    if interval:
        assert u.a>0 and u.b<S and (u-k).a>0 and (k-u**3).a>0
        z=iv(0)
        n=0
        while r.b>S//10**19:
            z+=r/(k-u*r)
            r*=q
            n+=1
            assert n<100000
        z+=I(0,(r/(k-u*r)/(1-q)).b)
        return (u-k)*z-1
    if u<=k:return -1.
    if u**3>=k:return 1.
    z=0.
    while r>1e-18:
        z+=r/(k-u*r)
        r*=q
    return (u-k)*z-1

def bracket(search,test,width=10**11):
    lo,hi=0.,.20
    for _ in range(50):
        mid=(lo+hi)/2
        if search(mid)>0:lo=mid
        else:hi=mid
    a=int(lo*width)
    l,r=Q(a,width),Q(a+1,width)
    assert signed(test(iv(l)))==1 and signed(test(iv(r)))==-1,(l,r)
    return float(l),float(r)

def time_lower(k,area):
    # kL*diameter(B)=area. Necessary dimensionless bound uses F1 of review/geometry.
    a,b=1e-12,2.
    for _ in range(90):
        m=(a+b)/2
        if -expm1(-m)>k*m:a=m
        else:b=m
    return area/(3*k*b)

def main():
    for r in (1,2,5,20):
        l,h=bracket(lambda g:unequal(g,float(r)),lambda g:unequal(g,iv(r),True))
        print('b/a = %2d, %.11f < gap/a < %.11f' % (r,l,h))
    l,h=bracket(lambda g:equal(2*g,.5),lambda g:equal(2*g,iv(Q(1,2)),True))
    print('half-space limit %.11f < gap/a < %.11f'%(l,h))
    for value in (Q(1,5),Q(147,1000)):
        k=1/sqrt(1+value)
        j=1/iv(1+value).sqrt()
        l,h=bracket(lambda g:equal(g,k),lambda g:equal(g,j,True),10**13)
        print('C=1, u=%s, k=%.12f, %.13f < gap/R < %.13f'%(value,k,l,h))
    print('k, gap/R bracket, minimum enclosing radius in mm for a 1 um gap, duration scale in s')
    rows=[(999,40.5),(995,1+.995*36/pi),(993,1+.993*49/pi),
          (990,1+.990*2*36/pi),(986,1+.986*9*25/pi),
          (970,23/2),(970,31/2),(950,47/2),(950,63/2),(940,95/2),(935,191/2),(934,511/2)]
    for kk,f in rows:
        k=kk/1000
        l,h=bracket(lambda g:equal(g,k),lambda g:equal(g,iv(Q(kk,1000)),True),10**13)
        seconds=time_lower(k,pi*f)*(6.62607015e-34/(2*pi)*1e-6)/(6.67430e-11*1e-28)
        print('%.3f %.13f %.13f %.7g mm %.8g s'%(k,l,h,.001/h,seconds))

if __name__=='__main__':
    main()
