import Mathlib.Data.Nat.Basic

/-! Paper II, Fourier-grid threshold. A scalar lower certificate using
a three-component reflection and one spectator. The four iterations
only generate trial directions. No claim about convergence is needed.
All floors, including both sides of the final comparison, are evaluated
by the kernel. -/

namespace Mediation.Ridge
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def step : ℕ := 4096
def base : ℕ := 10^23
def root : ℕ := 99999985262752665217069
def scale : ℕ := 10^12
def rate : ℕ := 231400414813

def powLow : ℕ → ℕ → ℕ
  | 0, _ => base
  | n+1, j =>
    let m := powLow n (j/2)
    if j%2 = 0 then m*m/base else m*m*root/(base*base)

def mass (j : ℕ) :=
  let d := 240000*step^4
  powLow 28 (j*j) * (d - 989*200*step^2 + 989^2*j*j) / d

def proposal (R L : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,rate*R/(2*R-L))
  | n+1 =>
    let q := (proposal R L n).2
    let p := rate*L*q*scale/((L+R)*scale^2+R*rate*q)
    (p,rate*(R*scale^2+L*p*scale)/((2*R-L)*scale^2+R*rate*q))

def boost (R L p q : ℕ) :=
  2*rate*q*(R*scale+L*p)/(scale*(scale^2+p^2+q^2))
def cost (R L T p q : ℕ) :=
  (R*(p^2+2*q^2)+L*(scale^2+2*p^2)+T*scale^2)/(scale^2+p^2+q^2)

def trial (i : ℕ) :=
  let j := 2*i+1
  let R := mass j
  let L := mass (2*step-j)
  let T := mass (2*step+j)
  let f := proposal R L 4
  (boost R L f.1 f.2,cost R L T f.1 f.2)

def total : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => let u := total n; let f := trial n; (u.1+f.1,u.2+f.2)

theorem integer_margin : (total 2048).2 + 96*10^15 < (total 2048).1 := by
  decide +kernel

end Mediation.Ridge
