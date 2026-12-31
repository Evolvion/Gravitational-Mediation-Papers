#!/usr/bin/env python3
"""One-bit readout of the phase test, with controls and a conditional binomial rule.
This supplements design.py. The phase and visibility assumptions are the same.
"""
from design import Plan, predict, tail_upper
from control import independent_tail
from decimal import Decimal
from fractions import Fraction as Q
import math

def main():
    # Keep the new forecast downstream of the same trajectory, bias and spin targets.
    plan=Plan()
    assert plan.spin==.01 and plan.read_error==.005
    physics=predict(plan)
    assert physics['hfloor']>=1.07113
    n,k=10900,9643
    lo,hi=Q('1.414213'),Q('1.414214')
    assert lo**2<2<hi**2
    # Extra waiting of up to 10 ms after recombination charged at 100 s T2.
    # exp(-delta)>=1-delta. Bias .005 in h units, missing outcomes .001.
    floor=Q('1.07113')*Q('.9999')-Q('.005')-2*hi*Q('.001')
    assert floor>Q('1.06319')
    def score(h,y,r):
        return (125*(Q(1,2)+h/(2*r))+18*(1-y))/143
    # The unknown nonnegative control-failure term has nonpositive coefficient.
    assert 125*Q('.405')<=36*lo
    null=score(Q('1.015')+Q('.405')*Q('.005'),Q(0),lo)
    signal=score(Q('1.06319'),Q('.015'),hi)
    assert null<Q('.877249')<Q('.8773') and signal>Q('.889627')>Q('.8896')
    alpha=tail_upper(n,k,.8773)
    miss=tail_upper(n,k,.8896,False)
    assert alpha<Decimal('.009380') and miss<Decimal('.049678')
    assert abs(independent_tail(n,k,.8773)-float(alpha))<2e-10
    assert abs(independent_tail(n,k,.8896,False)-float(miss))<2e-10
    print('125:18 conditional readout, h floor %.9f, p0 upper %.9f, p1 lower %.9f' %
          (float(floor),float(null),float(signal)))
    print('attempts',n,'pass threshold',k,'alpha <=',alpha,'miss <=',miss)
    print('hours at 10 s including conditional readout',n/360,
          'expected controls',18*n/143)
    # Forecast the additional one-way latency that would use up a given power margin.
    for p in [.8896,.8773]:
        h=2*math.sqrt(2)*((143*p-18*.985)/125-.5)
        need=h+.005+2*math.sqrt(2)*.001
        print('at p=%.4f, spin-only waiting threshold %.6g s' %
              (p,-math.log(need/1.07113)/plan.spin))

if __name__=='__main__':main()
