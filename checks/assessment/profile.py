#!/usr/bin/env python3
"""A volume-supported two-against-48 design with fixed mass and first moment.
Rational bounds on Newtonian energies, directions, readout and mass transport.
SI statements are conditional on nominal constants, profiles, and an ideal hold.
"""
from fractions import Fraction as Q
from certify_paths import I, iv, PI, S, fourier, SQ2

def enclose(a,b):
    return I(iv(a).a,iv(b).b)

def refined(z,w,s,r):
    # Uniform radius on [r,1]. For the self term, integrate over the ratio of
    # the smaller to the larger radius. For the cross term expand from the faces.
    from math import comb
    eps=1-r
    elo=ehi=hlo=hhi=Q(0)
    for t,b in zip(z,w):
        for u,c in zip(z,w):
            a=t*u
            den=s-t-u
            x=a*eps/(1-a)
            assert 0<=x<Q(1,500) and 0<=(t+u)*eps/den<Q(1,400)
            def Jterm(n):
                return 2/eps*(1+x)*(-x)**n/(n+1)
            def Hterm(n):
                return (-eps/den)**n/den*sum(comb(n,k)*t**k*u**(n-k)/((k+1)*(n-k+1))
                                            for k in range(n+1))
            je=sum(Jterm(n) for n in range(11))
            he=sum(Hterm(n) for n in range(11))
            jlo,jhi=sorted([b*c*je,b*c*(je+Jterm(11))])
            hlow,hhigh=sorted([b*c*he,b*c*(he+Hterm(11))])
            elo+=jlo
            ehi+=jhi
            hlo+=hlow
            hhi+=hhigh
    assert 0<ehi-elo<Q(1,10**24) and 0<hhi-hlo<Q(1,10**24)
    return elo,ehi,hlo,hhi

def geometry():
    outer=Q(2,1000)
    width=Q(50,10**9)
    gap=Q(1,10**6)
    mass=Q(3,10**13)
    t=Q(99,100)
    s=2+gap/outer
    r=1-width/outer
    p=Q(8,9)
    q=p*t
    z=[t,Q(0),q]
    w=[p,1-p,-1]
    assert q==Q(88,100) and sum(w)==sum(x*y for x,y in zip(z,w))==0
    # The signed angular moments are t^l (p-p^l) for l>=1.
    J=lambda a:sum(x*y/(1-b*c*a) for b,x in zip(z,w) for c,y in zip(z,w))
    H=lambda a:sum(x*y/(s-(b+c)*a) for b,x in zip(z,w) for c,y in zip(z,w))
    elo,ehi=J(r),J(1)/r
    hlo,hhi=H(r),H(1)
    E,Hc=enclose(elo,ehi),enclose(hlo,hhi)
    assert elo>Q('30.275') and ehi<Q('30.324')
    assert hlo>Q('28.992') and hhi<Q('29.082')
    k=Hc/E
    assert k.a>9561*S//10000 and k.b<9606*S//10000
    print('normalized self, cross, k',E,Hc,k)
    peak=lambda x:(1+x)/(1-x)**2
    rho=mass*max(p*peak(t)+(1-p),peak(q))/(4*PI*outer**2*r**2*width)
    assert rho.b<2112*S
    print('peak density upper expression in kg/m^3',rho)

    G=Q('6.67430e-11')
    PLANCK=Q('6.62607015e-34')
    T=Q(51,100)
    assert mass**2*T==Q(1,10**14)**2*459
    scale=(G*mass**2*T*2/(PLANCK*outer)*PI*E).sqrt()
    D=47*PI.sqrt()/4
    L=2*PI.sqrt()/k
    assert L.b<D.a and 20970*S//1000<scale.a<=scale.b<20987*S//1000
    contrast=D/scale
    assert contrast.a>992*S//1000 and contrast.b<994*S//1000
    print('scale, Alice span, Bob span, Bob fraction',scale,L,D,contrast)

    j0,j1,h0,h1=refined(z,w,s,r)
    assert elo<j0<j1<ehi and hlo<h0<h1<hhi
    selfE,crossH=enclose(j0,j1),enclose(h0,h1)
    k=crossH/selfE
    print('integrated energies and k',selfE,crossH,k)
    scale=(G*mass**2*T*2/(PLANCK*outer)*PI*selfE).sqrt()
    L=2*PI.sqrt()/k
    print('integrated scale, fractional spans',scale,L/scale,D/scale)
    for value,lower in [(selfE,3030697004006),(crossH,2903671018517),(k,95808687396)]:
        assert lower*S//10**11 < value.a <= value.b < (lower+1)*S//10**11
    xa=Q('0.17634886')
    xb=Q('0.99262548')
    assert Q('.992')<xb<Q('.994')
    contrast=iv(xb)
    def worst(delta):
        return max(abs(delta.a),abs(delta.b))
    assert worst(xa*scale-L)<2*S//10**7 and worst(xb*scale-D)<2*S//10**7
    # Common fractional variation in G*m^2*T/(hbar*R), at fixed normalized geometry.
    factor=enclose(Q('.99995'),Q('1.00005')).sqrt()
    da,db=worst(xa*scale*factor-L),worst(xb*scale*factor-D)
    assert da<94*S//10**6 and db<526*S//10**6
    assert 24*da+5*db<490*S//100000
    print('max errors in normalized spans',da/S,db/S,'trace distance <= .00245')
    # Marginal standard deviations give a lower bound for any transport plan.
    mr=(1+r)/2
    r2=(1+r+r*r)/3
    def std(f):
        l2=q*q+f*(p*t*t-q*q)
        return ((1+2*l2)*r2/3-(mr*q)**2).sqrt(),((1-l2)*r2*2/3).sqrt()
    zp,lp=std((1+contrast)/2)
    zm,lm=std((1-contrast)/2)
    assert zp.a>zm.b and lm.a>lp.b
    rms=((zp-zm)**2+(lm-lp)**2).sqrt()*outer*10**6
    assert rms.a>272*S
    print('RMS transport lower expression, micrometres',rms)

    # G_f in the Fourier formula has a positive, k-independent factor
    # times exp(-pi m (k^-2-1)/2). Check the sign via two interval values.
    score=fourier(48,4,Q('0.95808'),Q(2,9))
    assert fourier(48,4,Q('0.95'),Q(2,9)).b<score.a
    assert score.a>207167887*S//10**8
    nominal_cost=4*SQ2*Q(29,10**7)
    assert nominal_cost.b<17*S//10**6
    assert (score-nominal_cost).a>20716*S//10**4
    reported=score*Q(99,100)**2
    degraded=reported-4*SQ2*Q(5,1000)
    assert reported.a>2028*S//1000 and degraded.a>200216*S//100000
    print('ideal lower expression',score,'with independent 0.5% flips',reported)
    print('and trace distance 0.005 charged at full range',degraded)
    return elo,ehi,hlo,hhi

if __name__=='__main__':geometry()
