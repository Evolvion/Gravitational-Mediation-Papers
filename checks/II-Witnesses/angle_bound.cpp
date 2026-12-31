// Paper II. Upper cubics for all angles at the core of the exclusion.
// C++17 with signed 128-bit integers. Doubles only suggest coefficients.
// See fast_limit.py for the positive quadrature, cells and final test.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>

using I = __int128;
using Z = int64_t;
constexpr Z S = 40000000000LL;
constexpr Z W = 1000000000000000000LL;
constexpr int choose[10][10] = {
    {1},{1,1},{1,2,1},{1,3,3,1},{1,4,6,4,1},{1,5,10,10,5,1},
    {1,6,15,20,15,6,1},{1,7,21,35,35,21,7,1},
    {1,8,28,56,70,56,28,8,1},{1,9,36,84,126,126,84,36,9,1}
};

// Coefficients in Bernstein form, multiplied by binomial coefficients.
// Products of these arrays are ordinary convolutions.
struct Arc {
    int l,r;
    I Z1[4]{}, Z2[7]{}, Z3[10]{}, Z9[10]{};
    I total[4]{};
    Arc(int l_, int r_) : l(l_),r(r_) {
        // Powers of 10z, elevated to degrees 3, 6, 9. Also 10z in degree 9.
        int z[2]={l,r};
        for(int i=0;i<2;++i){
            for(int j=0;j<=2;++j) Z1[i+j]+=z[i]*choose[2][j];
            for(int j=0;j<=8;++j) Z9[i+j]+=z[i]*choose[8][j];
            for(int j=0;j<2;++j){
                for(int k=0;k<=4;++k) Z2[i+j+k]+=z[i]*z[j]*choose[4][k];
                for(int k=0;k<2;++k)
                    for(int t=0;t<=6;++t) Z3[i+j+k+t]+=z[i]*z[j]*z[k]*choose[6][t];
            }
        }
    }

    void add(Z mass, Z a, Z r0, Z r1, Z d0, Z d1) {
        // Try the interpolant at the endpoints and the two trisections.
        // Neither approximation quality nor convergence is assumed.
        auto attempt = [&](int k){
            double z=(l*(3-k)+r*k)/30.0;
            double A=1.0-(2*r0+r1*z*z)/S;
            double B=(d0-d1*z*z)*z/S;
            double p=a*z/S;
            double b=std::sqrt(A);
            for(int it=0;it<6;++it)
                b-=((b+p)*(b*b-A)-B)/(3*b*b+2*p*b-A);
            return b;
        };
        double f=attempt(0), g=attempt(3);
        double x=27*attempt(1)-8*f-g, y=27*attempt(2)-f-8*g;
        double proposal[4]={f,(2*x-y)/18,(2*y-x)/18,g};
        Z b[4]{};
        I P[4]{}, L[4]{}, R[7]{}, F[10]{};
        for(int k=0;k<4;++k) {
            assert(proposal[k]>.4 && proposal[k]<1.1);
            b[k]=std::llround(proposal[k]*S);
            assert(b[k]>=45*S/100 && b[k]<=105*S/100);
            P[k]=b[k]*choose[3][k];
            L[k]=10*P[k]+a*Z1[k];
        }
        // F = (P+a*z)(P^2 - 1 + 2*r0 + r1*z^2) - d0*z + d1*z^3.
        // Units: 1/(1000*S^3). Bounds in fast_limit.py.
        for(int k=0;k<=6;++k)
            R[k]=I(S)*(100*(2*r0-S)*choose[6][k]+r1*Z2[k]);
        for(int i=0;i<4;++i)
            for(int j=0;j<4;++j) R[i+j]+=100*P[i]*P[j];
        for(int i=0;i<4;++i)
            for(int j=0;j<7;++j) F[i+j]+=L[i]*R[j];
        I err=0;
        for(int i=0;i<10;++i){
            F[i]+=I(S)*S*(d1*Z3[i]-100*d0*Z9[i]);
            if(F[i]<0) {
                I den=I(1000)*S*S*choose[9][i];
                err=std::max(err, (-F[i]+den-1)/den);
            }
        }
        // Adding 40/S covers all coefficient rounding. T-P <= 3(-F)_+.
        assert(err<=S);
        for(int i=0;i<4;++i) total[i]+=mass*(b[i]+3*(err+40));
    }
};

struct Bound {
    Z num,den;
    Arc arcs[3] = {Arc(0,5),Arc(5,9),Arc(9,10)};
    Bound(Z a,Z b) : num(a),den(b) {
        assert(den>0 && den<=W && num>=0 && I(100)*num<=I(7)*den);
    }
    void triple(Z x,Z y) {
        assert(x>=0 && y>=0);
        if(!x && !y) return;
        // Exact sign including very small imbalances, then fixed-point.
        Z m=I(num)*S/den;
        Z a=(I(x-y)*den>=I(x+y)*num) ? m : -m;
        Z t=I(x-y)*S/(x+y);
        Z r0=(I(S)*S-I(t)*t)/(4*S);
        Z c=I(m)*m/S;
        Z r1=I(r0)*(S+c)/S;
        Z d0=I(r0)*std::abs(t-m)/S;
        Z d1=I(d0)*c/S;
        assert(r0>=0 && r0<=S/4 && r1>=0 && r1<=S/3);
        assert(d0>=0 && d0<=S/3 && d1>=0 && d1<=S/3);
        for(auto& arc:arcs) arc.add(x+y,a,r0,r1,d0,d1);
    }
};

int main(){
#ifdef NDEBUG
    return 2;
#endif
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int n,count;
    while(std::cin>>n>>count) {
        assert(n>0 && n%2==0 && n<=16384 && count>0);
        // F for nonnegative half-integers up through t < 3/2.
        std::vector<Z> f(3*n/2);
        I mass=0;
        for(auto& val:f){
            std::cin>>val;
            assert(std::cin && val>=0 && val<=W);
            mass+=2*val;
        }
        assert(mass>W/2 && mass<I(2)*W);
        for(int z=0;z<count;++z) {
            Z a,b;
            std::cin>>a>>b;
            assert(std::cin);
            Bound B(a,b);
            for(int j=0;j<n/2;++j){
                // Center at +/- (j+1/2)/n. The two neighbours share
                // the middle edge in proportion to their masses.
                Z l=f[n-1-j], r=f[n+j], y=f[j];
                Z t=(l+r) ? I(y)*l/(l+r) : y;
                assert(t>=0 && t<=y);
                B.triple(l,t);
                B.triple(y-t,r);
                B.triple(r,y-t);
                B.triple(t,l);
            }
            // Round the weighted sum of normalized upper cubics upwards
            // in units 1/W. Every path mass has been used exactly once.
            std::cout << Z(mass);
            for(auto& arc:B.arcs) for(auto v:arc.total) {
                assert(v>=0 && v<I(8)*S*W);
                std::cout << " " << Z((v+S-1)/S);
            }
            std::cout << "\n";
        }
    }
}
