#!/usr/bin/env python3
"""Exact lower witness for the retarded scalar kernel at D/R=2.0454.
All lengths are multiplied by 10000 and the common charge scale is irrelevant.
A shell carries sum_l (2l+1)c_l P_l(z) dOmega/(4 pi) with z pointing inward.
Only integer polynomial calculations and Fractions are used.
"""
from fractions import Fraction as Q
from math import comb,lcm,prod

unit,spacing,hold=10000,20454,10200
rad=[10000,8400,6800,5200,3600,2000]
coeff=[
    [-1136638,-4653444,-4409862,-4052474,-3630934,-3133231,-2633793,-2217197,-1890098,-1612722,-1353767,-1115577,-915794,-759541,-634504,-526862,-432321,-352980,-289363,-238034,-195053,-158811,-129060,-104953,-84988,-68215,-54528],
    [373982,-4355,-16862,-46689,-48184,-6627,28056,20752,-7892,-19348,-6232,8852,8295,-1574,-5942,-1865,2658,2142,-803,-1563,-63,846,125,-603,-201,511,379],
    [305205,20314,-1372,-40800,-38779,4903,30387,11134,-15856,-15193,3687,11590,2236,-6714,-4042,2939,3739,-608,-2705,-418,1701,752,-1070,-878,570,870,-187],
    [229339,34121,6757,-36126,-30822,11623,26581,1792,-17439,-7592,9054,8018,-3598,-6601,409,4683,1181,-2925,-1653,1637,1657,-777,-1474,194,1210,188,-918],
    [151183,38222,11267,-29506,-22313,12716,18413,-3336,-12756,-1164,8168,2781,-4825,-3113,2520,2818,-1061,-2275,196,1723,300,-1225,-551,801,648,-458,-645],
    [76929,31581,11590,-16405,-11443,7245,7795,-2825,-5067,748,3183,173,-1879,-526,1049,603,-509,-548,167,437,35,-311,-144,190,188,-86,-188],
]
L=len(coeff[0])-1
assert all(len(p)==L+1 for p in coeff) and len(rad)==len(coeff)
assert sum(p[0] for p in coeff)==0
M=prod(range(1,2*L+2,2))*2*hold*lcm(*range(1,L+2))

def plus(*polys):
    r=[0]*max(map(len,polys))
    for p in polys:
        for i,v in enumerate(p):
            r[i]+=v
    return r
def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        if a:
            for j,b in enumerate(q):
                if b:r[i+j]+=a*b
    return r
def times(p,k):
    return [v*k for v in p]
def sub(p,q):
    return plus(p,times(q,-1))
def div(p,n):
    assert all(v%n==0 for v in p)
    return [v//n for v in p]
def powers(p,n):
    s=[[1]]
    for _ in range(n):
        s.append(mul(p,s[-1]))
    return s
def leg(T,U):
    # Return (2U)^j P_j(T/U) by integer recurrence for polynomial T and U.
    b=[[1],times(T,2)]
    U2=mul(U,U)
    for j in range(1,L):
        b.append(div(sub(times(mul(T,b[-1]),2*(2*j+1)),times(mul(U2,b[-2]),4*j)),j+1))
    return b

def primitives(R,b,lo,hi):
    # For A=R^2+b^2, U=2bR, return the polynomials
    # M*(2U)^j integral_lo^hi (1-r/hold) P_j((A-r^2)/U) dr.
    A=plus(mul(R,R),[b*b])
    U=times(R,2*b)
    left=powers(sub(A,mul(lo,lo)),L+1)
    right=powers(sub(A,mul(hi,hi)),L+1)
    vals=[]
    prev=[0]
    for k in range(L+1):
        boundary=sub(mul(hi,right[k]),mul(lo,left[k]))
        h=div(plus(times(boundary,M),times(mul(A,prev),2*k)),2*k+1)
        # integral r(A-r²)^k dr = -(A-r²)^(k+1)/(2k+2)
        vals.append(plus(h,div(times(sub(right[k+1],left[k+1]),M),2*hold*(k+1))))
        prev=h
    us=powers(mul(U,U),L//2)
    return [plus(*(times(mul(us[l],vals[j-2*l]),(-1)**l*comb(j,l)*comb(2*j-2*l,j))
                   for l in range(j//2+1))) for j in range(L+1)]

def self_pair(a,b,c,d):
    if abs(a-b)>=hold:return Q(0)
    v=primitives([a],b,[abs(a-b)],[min(a+b,hold)])
    num=sum((2*j+1)*c[j]*d[j]*v[j][0]*(4*a*b)**(L-j) for j in range(L+1))
    return Q(num,2*a*b*M*(4*a*b)**L)

def cross_pair(a,b,c,d):
    s=spacing
    lo=s-a
    hi=min(s+a,hold+b)
    if lo>=hi:return Q(0)
    assert lo>b and lo>=hold-b # angular cone always partially illuminated in this example
    A=leg([s*s+a*a,0,-1],[2*s*a])
    B=leg([s*s-a*a,0,1],[0,2*s])
    V=primitives([0,1],b,[-b,1],[hold])
    # Put all terms over (4sa)^L (16sb)^L M R^(2L).
    outer=plus(*(times(A[j],(2*j+1)*c[j]*(4*s*a)**(L-j)) for j in range(L+1)))
    inner=plus(*([0]*(2*(L-j))+times(mul(B[j],V[j]),(2*j+1)*d[j]*(16*s*b)**(L-j))
                 for j in range(L+1)))
    poly=mul(outer,inner)
    assert poly[2*L-1]==0 # no logarithmic primitive is left in the Laurent polynomial
    acc=Q(0)
    for j,v in enumerate(poly):
        if v:
            e=j-2*L+1
            acc+=Q(v,e)*(Q(hi)**e-Q(lo)**e)
    return acc/(4*s*a*b*(4*s*a)**L*(16*s*b)**L*M)

def main():
    cross=energy=Q(0)
    for i,(a,c) in enumerate(zip(rad,coeff)):
        for j,(b,d) in enumerate(zip(rad,coeff)):
            if j<i:continue
            factor=1 if i==j else 2
            energy+=factor*self_pair(a,b,c,d)
            v=cross_pair(a,b,c,d)
            assert v==cross_pair(b,a,d,c)
            cross+=factor*v
    r=cross/energy
    assert cross>0 and energy>0 and 2*cross**2>energy**2
    low=int(10**12*r)
    assert Q(low,10**12)<r<Q(low+1,10**12)
    print('6 neutral-in-total shells, degree',L,'spacing',spacing,'hold',hold,'radius',unit)
    print('%d/10^12 < overlap < %d/10^12'%(low,low+1))
    print('2 * cross^2 > self^2 passed using integer comparisons')
if __name__=='__main__':main()
