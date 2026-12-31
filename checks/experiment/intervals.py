#!/usr/bin/env python3
"""Directed analytic checks of the physical forecast *within its assumptions*.
No trajectory sampling. Implements the normalized ramp expansion in design.tex.
Only nominal constants and the stipulated tolerance box are covered.
"""
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'assessment'))
from certify_paths import S, I, iv, PI, expneg

G=Q('6.67430e-11')
PLANCK=Q('6.62607015e-34')
LIGHT=299792458
KB=Q('1.380649e-23')
HE=Q('6.64647699e-27')
RHO=3500
MU=Q('9.2740100657e-24')
U=Q(1,10**6)
GAS=Q('2e-16')
GAIN=Q('.99')
LAMBDA=Q(3,4)
er,ei=Q('5.68'),Q('.00011')
den=(er+2)**2+ei**2
fr,fi=((er-1)*(er+2)+ei**2)/den,3*ei/den

def hull(a,b):
    return I(iv(a).a,iv(b).b)

def cbrt(x):
    assert 0<x.a<=x.b<S
    def down(y):
        a,b=0,S
        while b-a>1:
            t=(a+b)//2
            if t**3<=y*S*S:a=t
            else:b=t
        return a
    z=I(down(x.a),down(x.b)+1)
    assert z.a**3<=x.a*S*S and z.b**3>=x.b*S*S
    return z

def shape(n,aspect,ramp):
    assert n in (1,7) and 0<aspect<Q(3,5) and 0<ramp<Q(1,2)
    # From p=1 on, the ratio of successive unsigned terms is no greater
    # than max(1,(n+2)/4)*aspect^2, which is strictly below one.
    assert max(Q(1),Q(n+2,4))*aspect**2<1
    val,scale=Q(0),Q(1)
    for p in range(1,64):
        scale *= -Q(n+2*p-2,2*p)*aspect**2
        moment=1-2*ramp+2*ramp*Q(comb(4*p,2*p),2**(4*p))
        val -= scale*moment
        if p==62: lower=val
    assert 0<val-lower<Q(1,10**21)
    return hull(lower,val)

def trig(x,even):
    # Taylor polynomial of degree at most 18 with Lagrange remainder on [0,1].
    assert 0<=x.a<=x.b<=S
    z=sum((-1)**(n//2)*x**n/factorial(n) for n in range(0 if even else 1,19,2))
    return z.widen(S//factorial(19)+1)

def readout(x):
    return GAIN*trig(x,True)+GAIN**2*trig(x,False)

def geometry(m,D,d,T,ramp,echo):
    # Radius cubed expressed in cubic micrometres, avoiding underflow.
    R3=(3*m/(4*RHO*U**3))/PI
    r=cbrt(R3)
    pref=T*G*m*m*2/(PLANCK*D*U)
    ratio=LAMBDA if echo else Q(1)
    retain=(1-ratio**6)/(1+ratio**7) if echo else Q(1)
    gravity=pref*PI*shape(1,d/D,ramp)*retain
    cp=(23*LIGHT*T*fr**2/(4*D**7*U))*R3**2*shape(7,d/D,ramp)/PI
    shortest=T*ramp*(ratio**7/(1+ratio**7) if echo else Q(1))
    gradient=(m*d*U*ratio/(4*MU*shortest**2))*PI**2
    return gravity,cp,gradient,r

def noise(m,d,T,ramp,echo):
    length=T+Q(1,10)*int(echo)
    J=T*(1-Q(5,4)*ramp)
    if echo:J*=(1+LAMBDA**9)/(1+LAMBDA**7)
    R3=(3*m/(4*RHO*U**3))/PI
    r=cbrt(R3)
    gas=(2*length*GAS*U**2/KB)*PI*r**2*((8*KB/HE)/PI).sqrt()
    accel=J*(m*d*U*Q('1e-16')/PLANCK)**2*PI**2
    k0=2*KB*U/(LIGHT*PLANCK)
    z6=PI**6/945
    z9=sum(Q(1,i**9) for i in range(1,81))
    z9=hull(z9,z9+Q(1,8*80**8))
    # Bound J2 from the two ramps exactly. Internal and bath temperatures are 1 K.
    thermal=(160*LIGHT*fi*d*d*J*k0**6/U)*z6*R3*PI**5
    scatter=(8*factorial(8)*LIGHT*(fr**2+fi**2)*d*d*J*k0**9/(9*U))*z9*R3**2*PI**8
    chi=gas+accel+thermal+scatter+Q('0.005')+length/100
    return expneg(chi),gas,accel,thermal,scatter

def main():
    data=json.loads((Path(__file__).parent/'results.json').read_text())
    m=Q('1e-14')
    for name in ['reference','slower','echo']:
        echo=name=='echo'
        rho=Q(2,5) if name=='slower' else Q(1,10)
        D=Q(35 if name=='slower' else 40)
        d=Q(20)
        c,cp,grad,r=geometry(m,D,d,Q(1),rho,echo)
        V,gas,acc,thermal,scatter=noise(m,d,Q(1),rho,echo)
        h=V*readout(c)
        cl=geometry(m*Q('.99'),D*Q('1.0125'),d*Q('.975'),Q('.995'),rho,echo)[0]-Q('.01')
        cu=geometry(m*Q('1.01'),D*Q('.9875'),d*Q('1.025'),Q('1.005'),rho,echo)[0]+Q('.01')
        vmin=noise(m*Q('1.01'),d*Q('1.025'),Q('1.005'),rho,echo)[0]
        assert 0<cl.a<cu.b<S//5
        a,b=readout(cl),readout(cu)
        assert a.b<b.a
        floor=vmin*a
        p=(2+Q('.405')+floor-Q('.005')-Q('.004')-Q('.405')*Q('.015'))/Q('4.405')
        dat=data[name]['output']
        # The analytic interval is independent of the stored float quadratures.
        # Compare absolute error at unit scale or relative error on large entries.
        for key,z in [('gravity',c),('cp_raw',cp),('gradient',grad),('radius',r*U),
                      ('gas',gas),('acceleration',acc),('thermal',thermal),('scatter',scatter),
                      ('visibility',V),('h',h),('cl',cl),('cu',cu),('vmin',vmin),
                      ('hfloor',floor),('p_signal',p)]:
            v=Q(str(dat[key]))
            eps=Q(1,10**12)*max(1,abs(v))
            assert (v-eps)*S<=z.a<=z.b<=(v+eps)*S,(key,z,v)
        assert Q(str(dat['p1']))*S<p.a and p.b<(Q(str(dat['p1']))+Q('.0001'))*S
        if name=='reference':
            assert floor.a>Q('1.07113')*S and vmin.a>Q('.97169')*S
            assert Q('277.63')*S<cp.a<cp.b<Q('277.64')*S
            assert 5321109*S<grad.a<=grad.b<5321110*S
        print(name,'nominal gravity, free-space phase, visibility, h',c,cp,V,h)
        print(name,'worst c endpoints, visibility lower expression',cl,cu,vmin)
        print(name,'conservative h and pass expressions',floor,p)
    print('All fixed-axis and conditional-readout input floors hold within the design model.')
if __name__=='__main__':main()
