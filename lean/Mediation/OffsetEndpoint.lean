import Mediation.OffsetHorner

/-! Certified modulus of the rounded Fourier polynomial at each endpoint.
The arithmetic conditions allow any supported precision with sufficient
headroom for the coefficient count. -/

noncomputable section
namespace Mediation.Planes.Offset
set_option maxHeartbeats 2600000

variable {Q : ℕ} {n : ℤ}

theorem charge_bound (hp : 0 < Q) (m : ℤ) :
    2 + (m:ℝ)*(4/(Q:ℝ)) ≤ ((2 - (-(4*m))/(Q:ℤ):ℤ):ℝ) := by
  have hh := (ediv_bound hp (-(4*m))).1
  rw [Int.cast_neg,Int.cast_mul,Int.cast_ofNat] at hh
  rw [Int.cast_sub,Int.cast_ofNat]
  rw [neg_div,mul_comm (4:ℝ),mul_div_assoc] at hh
  linarith only [hh]

theorem endpoint_units (hQ : Q ≤ 10^24) (hp : 0 < Q) {y : ℚ} (hl : 0 ≤ y) (hu : y ≤ 2)
    (v : List ℤ) (hlen : 8*v.length ≤ Q) :
    ‖series v (unit (-(y:ℝ)))‖ ≤ ((modulus (horner Q v y) + charge Q (mass v) v.length:ℤ):ℝ) := by
  have he := horner_error hQ hp hl hu v hlen (charge_bound hp _)
  rw [← exactFold_norm,Int.cast_add,charge,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,
    Int.cast_natCast]
  apply (norm_le_norm_sub_add _ (coord (horner Q v y))).trans
  rw [norm_sub_rev,add_comm]
  exact add_le_add (modulus_bound _) he

theorem endpoint_sound (hQ : Q ≤ 10^24) (hp : 0 < Q) (hn : 0 < n)
    (v : List ℤ) (hlen : 8*v.length ≤ Q) {w : ℚ} (hw : 0 ≤ w) (hu : w ≤ 2*n) :
    ‖series v (unit (-(w:ℝ)/n))‖ / Q ≤ (endpoint Q n (table v) w : ℝ) := by
  have h : (0:ℚ) < n := by exact_mod_cast hn
  have he := endpoint_units hQ hp (div_nonneg hw h.le) ((div_le_iff₀ h).mpr hu) v hlen
  rw [Rat.cast_div,Rat.cast_intCast,← neg_div] at he
  unfold endpoint table
  dsimp only
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  exact div_le_div_of_nonneg_right he (by positivity)

end Mediation.Planes.Offset
