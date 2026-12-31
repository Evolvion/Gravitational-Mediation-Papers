#!/usr/bin/env python3
"""Design checks for cancellation, resource limits and a second phase calculation."""
from design import (Plan, phases, predict, scenarios, coefficients, noise, B, P0, PEN, H0, BIAS, MISS_L,
                    G, HBAR, C, MU_B, E, EPS0, KB, HE)
from dataclasses import replace
from math import pi, exp, sin, cos, log, sqrt, fsum, lgamma, isclose
from fractions import Fraction as Q
import json
from pathlib import Path

def tiny(a,b,tol=1.e-10):
    assert abs(a-b)<tol, (a,b,abs(a-b))

def root(f,a,b):
    s=f(a)
    assert s*f(b)<0
    for _ in range(65):
        m=(a+b)/2
        if s*f(m)>0:
            a=m
        else:
            b=m
    return (a+b)/2

def exact_filter():
    """Verify identities with rational coefficients and mixed powers."""
    for q in (Q(3,4),Q(4,5),Q(7,8)):
        for ns in ((7,),(7,9),(3,7,8,9)):
            w=[Q(1)]
            for n in ns:
                w=[x-q**n*y for x,y in zip(w+[0],[0]+w)]
            norm=sum(abs(x) for x in w)
            P=lambda p: sum(v*q**(-k*p) for k,v in enumerate(w))/norm
            for n in ns:
                assert P(n)==0
            signal=Q(1)
            for n in ns:
                signal*= (1-q**(n-1))/(1+q**n)
            assert signal==P(1)
            assert all(x>0 for x in [signal,norm])
    t=root(lambda t: 1-7*t**6-6*t**7,0.,1.)
    print('seventh-power optimum if unrestricted %.12f' % t)
    for lower in [.01,.40,.65,.75,.9]:
        v=max(lower,t)
        A=(1+v)/(1+v**7)
        Emax=(v-v**7)/(1+v**7)
        tiny(v-A*v**7,Emax)
        tiny(1-A,-Emax)
        for k in range(1001):
            x=lower+(1-lower)*k/1000
            assert abs(x-A*x**7)<=Emax+5e-15
    # Short exact certificate for the constrained optimum at x=3/4.
    v=Q(3,4)
    A=(1+v)/(1+v**7)
    assert 7*A*v**6>1
    print('exact retention at 3/4 =', (1-v**6)/(1+v**7))

def symmetric_sum(a,n=12000):
    """Independent midpoints on all four actual branches, including both ramps."""
    w=coefficients(a)
    r=(3*a.mass/(4*pi*a.density))**(1/3)
    eps=complex(a.dielectric_real,a.dielectric_imag)
    cp=23*C/(4*pi)*r**6*(((eps-1)/(eps+2)).real**2)
    g=G*a.mass**2/HBAR
    result=[]
    for j,dur in enumerate(w):
        scale=a.ratio**j
        duration=a.seconds*abs(dur)
        frames=[]
        for i in range(n):
            t=(i+.5)/n
            shape=(1-cos(pi*min(t,1-t,a.ramp_fraction)/a.ramp_fraction))/2
            span=a.span*shape*scale
            r0=a.dist*scale
            direction=1 if dur>0 else -1
            rL=sqrt(r0**2+((span/2)*(1-direction))**2)
            rR=sqrt(r0**2+((span/2)*(1+direction))**2)
            frames.append((g*(1/rL-1/rR), cp*(rL**-7-rR**-7), (span/a.span)**2))
        result.append([duration*fsum(col)/n for col in zip(*frames)])
    return [fsum(col) for col in zip(*result)]

def independent_tail(n,k,p,high=True):
    """Independent float log-mass recurrence, starting at the tail threshold."""
    if not high:
        return independent_tail(n,n-k+1,1-p)
    l0 = (lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1)+k*log(p)+(n-k)*log(1-p))
    mult = 1.
    terms = [1.]
    for i in range(k,n):
        mult *= (n-i)*p/((i+1)*(1-p))
        terms.append(mult)
        if mult<1e-18:
            break
    return exp(l0)*fsum(terms)

def check_design():
    d=json.loads((Path(__file__).parent/'results.json').read_text())
    for key in ['reference','slower','echo','two_powers']:
        ps=scenarios()[key]
        z=d[key]['output']
        test=symmetric_sum(ps)
        tiny(test[0],z['gravity'],3e-11)
        tiny(test[1],z['cp_net'],1e-8)
        tiny(test[2],z['i2'],2e-11)
        if key!='two_powers':
            p=d[key]['counts']
            first=independent_tail(p['n'],p['k'],P0)
            second=independent_tail(p['n'],p['k'],z['p1'],False)
            tiny(first,float(p['alpha_upper']),2e-9)
            tiny(second,float(p['miss_upper']),2e-9)
            print(key,'type I %.10f, type II %.10f' % (first,second))
    a=Plan()
    z=phases(a)
    ratio=E**2/(4*pi*EPS0*G*a.mass**2)
    tiny(z['c_per_charge_pair']/z['gravity']/ratio,1.)
    print('charge pair / gravity = %.7g, CP suppression required %.7g' % (ratio,z['cp_raw']/(2*B)))
    print('gas density %.7g/m^3' % (a.pressure/(KB*a.bath)))
    for key,lo,hi in [('pressure',1e-16,1e-14),('acceleration',1e-17,1e-15),
                      ('spin',0.,1.),('jitter',.01,.8),('read_error',0.,.20),('internal',1.,25.),
                      ('mass',1.e-15,1.e-14),('span',1e-6,20e-6),('dist',36.e-6,100.e-6)]:
        def margin(x):
            r=predict(replace(a,**{key:x}))
            return r['p_signal']-P0
        print('%s zero-margin crossing %.10g' % (key,root(margin,lo,hi)))
    # Absolute units. Change one near-loop input while holding the far loop fixed.
    a=scenarios()['echo']
    w=coefficients(a)
    near=replace(a,reject_powers=(),seconds=a.seconds*abs(w[1]),
                 dist=a.dist*a.ratio,span=a.span*a.ratio)
    cp=phases(near)['cp_raw']
    tiny(cp,phases(a)['cp_first'])
    print('single-error timing %.9g s, common scale fractional %.9g' %
          (near.seconds*2*B/cp,1-(1+2*B/cp)**(-1/7)))
    for key in ['dist','span']:
        def remainder(change):
            return abs(phases(replace(near,**{key:getattr(near,key)+change}))['cp_raw']-cp)-2*B
        print('single-error',key,'%.9g m' %
              min(abs(root(remainder,0,sign*1e-8)) for sign in (-1,1)))
    # Count the laboratory scale and compare a recoil displacement over one second.
    print('equivalent radius ratio D/R',a.dist/(z['radius']+a.span/2))
    print('peak echo gradient for one Bohr magneton %.7g T/m' % noise(a)['gradient'])

if __name__=='__main__':
    exact_filter()
    check_design()
