#!/usr/bin/env python3
"""Prospective design calculations in SI. No measured outcomes or fit parameters.
Run with no arguments to compare the saved tables. Use --write to regenerate.
"""
from dataclasses import dataclass, replace, asdict
from decimal import Decimal as D, localcontext, ROUND_CEILING
from math import (pi, exp, sin, cos, log, sqrt, fsum, ceil, factorial, floor,
                  isclose, isfinite, nextafter)
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
import argparse, csv, io, json

HERE = Path(__file__).resolve().parent
G, HBAR, C, KB = 6.67430e-11, 6.62607015e-34/(2*pi), 299792458., 1.380649e-23
E, EPS0, MU_B, HE = 1.602176634e-19, 8.8541878188e-12, 9.2740100657e-24, 6.64647699e-27
Z6, Z9 = pi**6/945, 1.0020083928260822
# BOUNDS are requirements. A null result cannot be excluded until these are justified.
B, H0, PEN, BIAS, MISS_L, CONTROL_CAP, LOSS_MAX = .005, 1.010, .405, .005, .005, .015, .001
P0 = .777
assert H0>=sqrt(1+sin(4*B)) and PEN+H0>=sqrt(2)
assert (2+PEN+H0+BIAS+PEN*MISS_L)/(4+PEN) < P0

@dataclass(frozen=True)
class Plan:
    mass: float = 1e-14           # per sphere
    dist: float = 40e-6          # same-label centers in the largest loop
    span: float = 20e-6          # full branch separation of each sphere
    seconds: float = 1.0         # total time with loops, including ramps
    ramp_fraction: float = .1    # each side, relative to its own loop duration
    density: float = 3500.
    pressure: float = 2.e-16     # He gas, Pa
    bath: float = 1.
    internal: float = 1.
    dielectric_real: float = 5.68
    dielectric_imag: float = .00011
    acceleration: float = 1.e-16 # one-sided white ASD
    jitter: float = .100         # additional rms phase, accumulated over sequence
    spin: float = .010           # independent per-spin decay rate per s
    read_error: float = .005     # per reported spin
    ratio: float = .75           # scaling of successive geometric loops
    reject_powers: tuple = ()    # inverse powers to cancel in the idealized central potential
    dead: float = .1             # seconds between successive loops with paths closed

def coefficients(plan):
    """Signed weights sum to one in absolute value. No extra sign on w_i."""
    w = [1.]
    for n in plan.reject_powers:
        assert n>1 and 0<plan.ratio<1
        z = plan.ratio**n
        w = [x-z*y for x,y in zip(w+[0.],[0.]+w)]
    return [v/sum(map(abs,w)) for v in w]

@lru_cache(maxsize=256)
def shape(n,aspect,ramp,steps=1024):
    # Integral of the parallel-arm difference, scaled to one second and unit D.
    # expm1/log1p avoid cancellation for small splits.
    from math import expm1,log1p
    def f(u):
        return -expm1(-.5*n*log1p((aspect*u)**2))
    def g(i):
        return f((1-cos(pi*i/steps))/2)
    assert steps%2==0 and 0<ramp<.5
    mean = fsum((1 if i in (0,steps) else 4 if i%2 else 2)*g(i)
                for i in range(steps+1))/(3*steps)
    return (1-2*ramp)*f(1)+2*ramp*mean

def phases(a):
    radius = (3*a.mass/(4*pi*a.density))**(1/3)
    eps = complex(a.dielectric_real,a.dielectric_imag)
    pol = (eps-1)/(eps+2)
    w = coefficients(a)
    def contrast(n):
        return fsum(v*a.ratio**(-i*n) for i,v in enumerate(w))
    d = a.dist
    f = lambda n: a.seconds*shape(n,a.span/d,a.ramp_fraction)/d**n
    grav = G*a.mass**2/HBAR*f(1)
    cp = 23*C/(4*pi)*radius**6*pol.real**2*f(7)
    return dict(radius=radius, gravity=grav*contrast(1), cp_raw=cp,
                cp_net=cp*contrast(7), cp_first=cp*w[0], retention=contrast(1),
                c_per_charge_pair=E**2/(4*pi*EPS0*HBAR)*f(1)*contrast(1),
                min_ramp=min(map(abs,w))*a.seconds*a.ramp_fraction)

def noise(a):
    r = (3*a.mass/(4*pi*a.density))**(1/3)
    eps = complex(a.dielectric_real,a.dielectric_imag)
    f = (eps-1)/(eps+2)
    w = coefficients(a)
    total = a.seconds+a.dead*(len(w)-1)
    i2 = a.seconds*(1-1.25*a.ramp_fraction)*sum(
        abs(t)*a.ratio**(2*i) for i,t in enumerate(w))
    k = KB/(HBAR*C)
    # Conservative localization factors for the chosen geometric gas and Rayleigh model.
    gas = total*2*pi*r**2*(a.pressure/(KB*a.bath))*sqrt(8*KB*a.bath/(pi*HE))
    thermal = 80*Z6/pi*C*f.imag*r**3*a.span**2*k**6*(a.bath**6+a.internal**6)*i2
    scatter = 8/(9*pi)*factorial(8)*Z9*C*r**6*a.span**2*abs(f)**2*(k*a.bath)**9*i2
    accel = .25*(a.mass*a.span*a.acceleration/HBAR)**2*i2
    random = .5*a.jitter**2
    spin = total*a.spin
    chi = fsum([gas,thermal,scatter,accel,random,spin])
    force = max(a.mass*pi**2*a.span*a.ratio**i/(4*(a.seconds*abs(v)*a.ramp_fraction)**2)
                for i,v in enumerate(w))
    return dict(total_time=total, i2=i2, gas=gas, thermal=thermal, scatter=scatter,
                acceleration=accel, jitter=random, spin=spin, visibility=exp(-chi),
                equivalent_t2=total/chi if chi else None, force=force, gradient=force/MU_B)

def predict(a):
    # Common fractional changes across loops. Additional errors in their ratio
    # are part of the separate residual background budget (no claim they are small).
    nominal, deco = phases(a), noise(a)
    noisy = replace(a,mass=1.01*a.mass,span=1.025*a.span,seconds=1.005*a.seconds)
    weak = replace(a,mass=.99*a.mass,span=.975*a.span,dist=1.0125*a.dist,seconds=.995*a.seconds)
    c = nominal['gravity']
    cl = phases(weak)['gravity'] - 2*B
    cu = phases(replace(noisy,dist=.9875*a.dist))['gravity'] + 2*B
    gain = 1-2*a.read_error
    assert 0<gain<=1 and -.1<cl<=cu<pi/2
    response = lambda phi: gain*cos(phi)+gain**2*sin(phi)
    h = deco['visibility']*response(c)
    vmin = noise(noisy)['visibility']
    hfloor = vmin*min(response(cl),response(cu))
    # No assumed independence of missing science results, charge the full range.
    science_floor = hfloor-BIAS-4*LOSS_MAX
    p_signal = (2+PEN+science_floor-PEN*CONTROL_CAP)/(4+PEN)
    p1 = floor(p_signal*10000)/10000
    return dict(**nominal,**deco, cl=cl,cu=cu, h=h,vmin=vmin,hfloor=hfloor,
                science_floor=science_floor, p_signal=p_signal, p1=p1,
                signal_gap=science_floor-H0-BIAS-PEN*(CONTROL_CAP+MISS_L))

def KL(p,q):
    return p*log(p/q)+(1-p)*log((1-p)/(1-q))

def kl_plan(p1,p0=P0,alpha=.01,miss=.05):
    if p1<=p0:
        return None
    lo,hi = p0,p1
    for _ in range(64):
        u=(lo+hi)/2
        if KL(u,p0)*log(1/miss) < KL(u,p1)*log(1/alpha):
            lo = u
        else:
            hi = u
    u=(lo+hi)/2
    n=ceil(max(log(1/alpha)/KL(u,p0),log(1/miss)/KL(u,p1)))
    k=ceil(u*n)
    return n,k

def tail_upper(n,k,p,high=True):
    """Directed upper bound on P_p(X>=k) or P_p(X<k). p has a finite decimal string.
    Evaluate from an endpoint so every operation except exact 1-p is nonnegative.
    """
    with localcontext() as ctx:
        ctx.prec = 48
        ctx.rounding = ROUND_CEILING
        ctx.Emin=-99999999
        ctx.Emax=99999999
        q=D(str(p))
        if high:
            limit=n-k
        else:
            q=1-q
            limit=k-1
        assert 0<=limit<=n
        # Directed products only. Keep the integer power independent of libmpdec's pow.
        term, base, exponent = D(1), q, n
        while exponent:
            if exponent & 1:
                term *= base
            exponent //= 2
            if exponent:
                base *= base
        total=term
        for j in range(1,limit+1):
            term=term*(n-j+1)*(1-q)/j/q
            total+=term
        return total

def binomial_plan(p1):
    """Predeclare a rounded sample size near the normal forecast, then independently
    certify both binomial tails. The returned plan need not minimize N.
    """
    if p1<=P0:
        return None
    if p1-P0 < .001:
        return dict(large_n_kl=kl_plan(p1)[0])
    x=2.32635*sqrt(P0*(1-P0))
    y=1.64486*sqrt(p1*(1-p1))
    start=max(1,ceil(((x+y)/(p1-P0))**2/100))
    for j in range(25):
        n=100*(start+max(j,ceil(start*.003*j)))
        k=ceil(n*P0+x*sqrt(n)+.5)
        while tail_upper(n,k,P0)>D('.01'):
            k+=1
        a,b=tail_upper(n,k,P0),tail_upper(n,k,p1,False)
        if b<=D('.05'):
            return dict(n=n,k=k,alpha_upper=str(a),miss_upper=str(b),
                        kl_n=kl_plan(p1)[0],expected_controls=81*n/881,
                        hours_at_ten_seconds=10*n/3600)
    raise ArithmeticError('No certified plan found')

def scenarios():
    base=Plan()
    echo=replace(base,reject_powers=(7,))
    return dict(reference=base, echo=echo,
                slower=replace(base,dist=35e-6,ramp_fraction=.4),
                half_span=replace(base,span=10e-6),
                half_mass=replace(base,mass=5e-15), half_time=replace(base,seconds=.5),
                more_noise=replace(base,acceleration=3e-16),
                spin_two_seconds=replace(base,spin=.5),
                pressure=replace(base,pressure=2e-15),
                warm=replace(base,internal=5.,bath=5.),
                hotter=replace(base,internal=10.),
                two_powers=replace(base,reject_powers=(7,9),ratio=sqrt(.75)),
                two_heavy=replace(base,reject_powers=(7,9),ratio=sqrt(.75),mass=2e-14))

def outputs():
    plans=scenarios()
    data={name:dict(inputs=asdict(plan),output=predict(plan)) for name,plan in plans.items()}
    for key in ['reference','echo','two_heavy']:
        a=data[key]
        a['counts']=binomial_plan(a['output']['p1'])
    data['slower']['counts']=binomial_plan(data['slower']['output']['p1'])
    table=io.StringIO()
    wr=csv.writer(table,lineterminator='\n')
    wr.writerow(['scenario','mass_kg','far_distance_m','far_split_m','active_s','phase_rad',
                 'visibility','observed_h','p_signal_floor','p1_rounded','KL_planning_count'])
    def fmt(x):
        return format(x,'.10g')
    for name,p in plans.items():
        z=data[name]['output']
        k=kl_plan(z['p1'])
        wr.writerow([name]+list(map(fmt,[p.mass,p.dist,p.span,p.seconds,z['gravity'],z['visibility'],
                     z['h'],z['p_signal'],z['p1']]))+([k[0]] if k else ['']))
    return {'scenarios.csv':table.getvalue(),'results.json':json.dumps(data,indent=2,sort_keys=True)+'\n'}

def compare_predictions(saved, fresh, path='results'):
    """Compare decoded tables. Permit libm variation only in finite forecasts."""
    if type(saved) is not type(fresh):
        raise ValueError(f'{path} changed type')
    if isinstance(saved, dict):
        if saved.keys() != fresh.keys():
            raise ValueError(f'{path} changed keys: {sorted(saved.keys() ^ fresh.keys())}')
        for k in saved:
            compare_predictions(saved[k], fresh[k], f'{path}.{k}')
        return
    if isinstance(saved, list):
        if len(saved) != len(fresh):
            raise ValueError(f'{path} changed length')
        for i, (x, y) in enumerate(zip(saved, fresh)):
            compare_predictions(x, y, f'{path}[{i}]')
        return
    if isinstance(saved, float):
        if not (isfinite(saved) and isfinite(fresh)):
            raise ValueError(f'{path} has a nonfinite value')
        # p1 sets the statistical decision rule. Keep it and counts exact,
        # including the strings representing directed decimal bounds.
        if ('.output.' in path and not path.endswith('.p1')
                and isclose(saved, fresh, rel_tol=2e-13, abs_tol=0.0)):
            return
    if saved != fresh:
        raise ValueError(f'{path} differs ({saved!r} vs {fresh!r})')


def decode_table(body):
    def unique_keys(pairs):
        row = dict(pairs)
        if len(row) != len(pairs):
            raise ValueError('Duplicate key in forecast table')
        return row
    return json.loads(body, object_pairs_hook=unique_keys)


def check_comparison():
    tiny = 3e-31
    compare_predictions({'output': {'x': tiny}}, {'output': {'x': nextafter(tiny, 1.)}})
    for x, y in ((tiny, 1.001*tiny), (0., tiny), (tiny, -tiny),
                 (float('inf'), float('inf')), (float('nan'), 0.),
                 (1, 1.), (1, True), (2, 3), ('0.01', '0.010'),
                 ([2], [2, 3]), ({'x': 1}, {'y': 1}),
                 ({'p1': .7}, {'p1': nextafter(.7, 1.)})):
        try:
            compare_predictions({'output': x}, {'output': y})
        except ValueError:
            continue
        raise AssertionError(f'Unexpected agreement: {x!r}, {y!r}')


def main():
    check_comparison()
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    choices=parser.parse_args()
    outputs_now=outputs()
    for name,body in outputs_now.items():
        f=HERE/name
        if choices.write:
            f.write_text(body)
        elif name == 'results.json':
            try:
                compare_predictions(decode_table(f.read_text()), decode_table(body))
            except ValueError as exc:
                raise SystemExit(f'Prediction differs from {name}. {exc}') from exc
        elif f.read_text()!=body:
            raise SystemExit('Prediction differs from '+name+'. Compare with --write in a copy.')
    print(outputs_now['scenarios.csv'].rstrip())
    data=json.loads(outputs_now['results.json'])
    for name in ['reference','slower','echo','two_heavy']:
        print(name,data[name]['counts'])
    print("All entries are forecasts. No experimental data.")
if __name__=='__main__':
    main()
