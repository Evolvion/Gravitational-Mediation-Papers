import Mediation.Geometry

/-! Paper II, Appendix D. Entire-square sign of the bivariate
polynomial in the minus-block argument. Coefficients below include the
two binomial factors and a common factor of 2304. The kernel checks the
polynomial identity and the sign of each coefficient independently. -/

noncomputable section
namespace Mediation.Gain
set_option maxHeartbeats 24000000
set_option maxRecDepth 3600

/-- r = √2, s = √5. In particular w₀ = 1 - r/2. -/
def polynomial (u v r s : ℝ) : ℝ :=
  let t := (1-u)/2
  let δ := t*v/3
  let x := (1+t)/3 + δ
  let e := (1+2*t^2)/3
  let c := 2-t
  let a := 3*(1-r/2)
  let l := (7+3*s+u)/4
  let g := c-a*x
  let j := c-a*e
  (l*g^2-j^2)*(l-x^2)-l*(2*j-2*x*g+(t-δ)*(c*r/2-a*δ))^2

def row (v a b c d e : ℝ) : ℝ :=
  a*(1-v)^4 + b*v*(1-v)^3 + c*v^2*(1-v)^2 + d*v^3*(1-v) + e*v^4

theorem row_nonneg {v a b c d e : ℝ} (vl : 0 ≤ v) (vh : v ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ row v a b c d e := by
  have hn := sub_nonneg.mpr vh
  unfold row
  positivity

def row0 (v r s : ℝ) := row v
  (0)
  (18144 + 7776*s - 11664*r - 5184*r*s)
  (58572 + 25164*s - 38880*r - 17280*r*s)
  (60864 + 26208*s - 41256*r - 18360*r*s)
  (20016 + 8640*s - 13760*r - 6144*r*s)

def row1 (v r s : ℝ) := row v
  (9720 + 5508*s - 7128*r - 3240*r*s)
  (106992 + 50760*s - 67968*r - 30888*r*s)
  (276036 + 125316*s - 175608*r - 79704*r*s)
  (264896 + 118320*s - 171464*r - 77928*r*s)
  (85232 + 37896*s - 56096*r - 25632*r*s)

def row2 (v r s : ℝ) := row v
  (26334 + 15768*s - 16920*r - 5616*r*s)
  (200268 + 101664*s - 110772*r - 43200*r*s)
  (459082 + 218148*s - 251856*r - 105408*r*s)
  (418184 + 192624*s - 234948*r - 102072*r*s)
  (132556 + 60192*s - 76624*r - 34128*r*s)

def row3 (v r s : ℝ) := row v
  (24912 + 18900*s - 5640*r + 3384*r*s)
  (155704 + 96360*s - 30976*r + 7224*r*s)
  (326672 + 180300*s - 73408*r - 5112*r*s)
  (284600 + 146640*s - 75168*r - 17880*r*s)
  (88720 + 43800*s - 27096*r - 8928*r*s)

def row4 (v r s : ℝ) := row v
  (14498 + 15408*s + 13072*r + 12576*r*s)
  (67300 + 63408*s + 65028*r + 54096*r*s)
  (116926 + 98880*s + 112792*r + 85104*r*s)
  (89944 + 69168*s + 82788*r + 58224*r*s)
  (25820 + 18288*s + 21952*r + 14640*r*s)

def row5 (v r s : ℝ) := row v
  (10136 + 9648*s + 11576*r + 8736*r*s)
  (38712 + 37248*s + 52192*r + 37056*r*s)
  (55320 + 53856*s + 87120*r + 58752*r*s)
  (35048 + 34560*s + 63968*r + 41280*r*s)
  (8304 + 8304*s + 17464*r + 10848*r*s)

def row6 (v r s : ℝ) := row v
  (3960 + 2880*s + 2640*r + 1920*r*s)
  (15840 + 11520*s + 10560*r + 7680*r*s)
  (23760 + 17280*s + 15840*r + 11520*r*s)
  (15840 + 11520*s + 10560*r + 7680*r*s)
  (3960 + 2880*s + 2640*r + 1920*r*s)

def surface (u v r s : ℝ) :=
  row0 v r s * (1-u)^6 +
  row1 v r s * u^1 * (1-u)^5 +
  row2 v r s * u^2 * (1-u)^4 +
  row3 v r s * u^3 * (1-u)^3 +
  row4 v r s * u^4 * (1-u)^2 +
  row5 v r s * u^5 * (1-u)^1 +
  row6 v r s * u^6

/-- Remainders from reducing the two radical squares. -/
def two (u v s : ℝ) : ℝ :=
    - 3645 + 729*s^2 + 6642*v + 3888*v*s + 486*v*s^2 + 225*v^2 + 270*v^2*s + 81*v^2*s^2 - 588*v^3
     - 252*v^3*s - 70*v^4 - 30*v^4*s + 7290*u + 2754*u*s - 486*u*s^2 - 8856*u*v - 5292*u*v*s
     - 648*u*v*s^2 - 912*u*v^2 - 702*u*v^2*s - 162*u*v^2*s^2 + 1708*u*v^3 + 768*u*v^3*s + 270*u*v^4
     + 120*u*v^4*s - 5850*u^2 - 3294*u^2*s + 81*u^2*s^2 + 2952*u^2*v + 1692*u^2*v*s + 162*u^2*v*s^2
     + 1378*u^2*v^2 + 702*u^2*v^2*s + 81*u^2*v^2*s^2 - 1592*u^2*v^3 - 792*u^2*v^3*s - 380*u^2*v^4
     - 180*u^2*v^4*s + 1380*u^3 + 1278*u^3*s - 772*u^3*v - 276*u^3*v*s - 900*u^3*v^2
     - 378*u^3*v^2*s + 408*u^3*v^3 + 288*u^3*v^3*s + 220*u^3*v^4 + 120*u^3*v^4*s - 13*u^4
     - 258*u^4*s + 94*u^4*v - 12*u^4*v*s + 193*u^4*v^2 + 108*u^4*v^2*s + 68*u^4*v^3 - 12*u^4*v^3*s
     - 30*u^4*v^4 - 30*u^4*v^4*s - 126*u^5 - 68*u^5*v + 12*u^5*v^2 - 4*u^5*v^3 - 10*u^5*v^4 + 4*u^6
     + 8*u^6*v + 4*u^6*v^2

def five (u v r : ℝ) : ℝ :=
    1458 + 972*v - 972*v*r + 486*v^2 - 324*v^2*r - 972*u + 1944*u*r - 2592*u*v + 1944*u*v*r
     - 972*u*v^2 + 648*u*v^2*r + 1458*u^2 - 648*u^2*r + 1620*u^2*v - 972*u^2*v*r + 486*u^2*v^2
     - 324*u^2*v^2*r


theorem identity (u v r s : ℝ) :
    2304 * polynomial u v r s =
    surface u v r s + (r^2-2)*two u v s + (s^2-5)*five u v r := by
  unfold polynomial surface row0 row1 row2 row3 row4 row5 row6 row two five
  ring

theorem nonnegative {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 ≤ polynomial u v (Real.sqrt 2) (Real.sqrt 5) := by
  let r := Real.sqrt 2
  let s := Real.sqrt 5
  have hr : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : s^2 = 5 := Real.sq_sqrt (by norm_num)
  have rl : 1.41421356 ≤ r := Real.le_sqrt_of_sq_le (by norm_num)
  have sl : 2.23606797 ≤ s := Real.le_sqrt_of_sq_le (by norm_num)
  have ru : r ≤ 1.41421357 := Real.sqrt_le_iff.mpr (by norm_num)
  have su : s ≤ 2.23606798 := Real.sqrt_le_iff.mpr (by norm_num)
  have pl := mul_le_mul rl sl (by norm_num) (by linarith only [rl])
  have pu := mul_le_mul ru su (by linarith only [sl]) (by norm_num)
  have h0 : 0 ≤ row0 v r s := by
    apply row_nonneg hv hv' <;> linarith only [rl,sl,ru,su,pl,pu]
  have h1 : 0 ≤ row1 v r s := by
    apply row_nonneg hv hv' <;> linarith only [rl,sl,ru,su,pl,pu]
  have h2 : 0 ≤ row2 v r s := by
    apply row_nonneg hv hv' <;> linarith only [rl,sl,ru,su,pl,pu]
  have h3 : 0 ≤ row3 v r s := by
    apply row_nonneg hv hv' <;> linarith only [rl,sl,ru,su,pl,pu]
  have h4 : 0 ≤ row4 v r s := by
    apply row_nonneg hv hv' <;> linarith only [rl,sl,ru,su,pl,pu]
  have h5 : 0 ≤ row5 v r s := by
    apply row_nonneg hv hv' <;> linarith only [rl,sl,ru,su,pl,pu]
  have h6 : 0 ≤ row6 v r s := by
    apply row_nonneg hv hv' <;> linarith only [rl,sl,ru,su,pl,pu]

  have tail := sub_nonneg.mpr hu'
  have h : 0 ≤ surface u v r s := by unfold surface; positivity
  have eq := identity u v r s
  rw [hr,hs,sub_self,sub_self,zero_mul,zero_mul,add_zero,add_zero] at eq
  change 0 ≤ polynomial u v r s
  linarith only [eq,h]

end Mediation.Gain
