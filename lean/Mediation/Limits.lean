import Mediation.AtanhGrid

/-! Paper II, Appendix D. Numerical certification of the
analytically defined constants. The sharp-control claim additionally needs
the barrier and attainment arguments. -/

noncomputable section
namespace Mediation.Limits
open Mediation.AtanhGrid Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

def lambda3 := Real.sqrt (7+3*Real.sqrt 5) / 2
def s3 := (lambda3-1)/(lambda3+1)
def p := (2+Real.sqrt 2)*(Real.sqrt 5-1)/4
def q := (2+Real.sqrt 2)*(Real.sqrt 5+1)/4
def gain := (p*artanh (1/(4*p-1))-q*artanh (1/(4*q+1)))/(p+q)
def s4 := tanh (artanh s3 + gain)

theorem radicals :
    1.414213562373095048801688 ≤ √2 ∧ √2 ≤ 1.414213562373095048801689 ∧
    2.236067977499789696409173 ≤ √5 ∧ √5 ≤ 2.236067977499789696409174 := by
  refine ⟨le_sqrt_of_sq_le ?_,sqrt_le_iff.mpr ?_,le_sqrt_of_sq_le ?_,sqrt_le_iff.mpr ?_⟩ <;>
    norm_num

theorem pq :
    1.05505001319871591900388 ≤ p ∧ p ≤ 1.05505001319871591900390 ∧
    2.76215679438526344340472 ≤ q ∧ q ≤ 2.76215679438526344340475 := by
  obtain ⟨r,R,s,S⟩ := radicals
  have lo := mul_le_mul r s (by norm_num) (by linarith only [r])
  have hi := mul_le_mul R S (by linarith only [s]) (by norm_num)
  unfold p q
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [r,R,s,S,lo,hi]

theorem lambda_interval :
    1.85122958682191611960098 ≤ lambda3 ∧ lambda3 ≤ 1.85122958682191611960100 := by
  obtain ⟨_,_,a,b⟩ := radicals
  unfold lambda3
  rw [le_div_iff₀ (by norm_num),div_le_iff₀ (by norm_num)]
  exact ⟨le_sqrt_of_sq_le (by linarith only [a]),sqrt_le_iff.mpr
    ⟨by norm_num,by linarith only [b]⟩⟩

theorem rank_three :
    0.29854824415270167067250 ≤ s3 ∧ s3 ≤ 0.29854824415270167067300 := by
  have hp : 0 < lambda3+1 := by linarith only [lambda_interval]
  unfold s3
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [lambda_interval]

theorem artanh_three :
    0.307925029919617120143 ≤ artanh s3 ∧ artanh s3 ≤ 0.307925029919617120145 := by
  have h := bracket (x:=s3) (a:=29854824415270167067250) (b:=29854824415270167067300)
    (by norm_num [realOf,base]; linarith only [rank_three])
    (by norm_num [realOf,base]; linarith only [rank_three]) (by norm_num [realOf,base])
  have hl : subtotal 29854824415270167067250 24 = 30792502991961712014327 := by decide +kernel
  have hu : subtotal 29854824415270167067300 24 = 30792502991961712014381 := by decide +kernel
  rw [hl,hu] at h
  norm_num [realOf,base] at h ⊢
  constructor <;> linarith only [h]

theorem left_log :
    0.321142613552060133518 ≤ artanh (1/(4*p-1)) ∧
    artanh (1/(4*p-1)) ≤ 0.321142613552060133520 := by
  have hp : 0 < 4*p-1 := by linarith only [pq]
  have h := bracket (x:=1/(4*p-1)) (a:=31053971293866784343000) (b:=31053971293866784343100)
    (by rw [le_div_iff₀ hp]; norm_num [realOf,base]; linarith only [pq])
    (by rw [div_le_iff₀ hp]; norm_num [realOf,base]; linarith only [pq]) (by norm_num [realOf,base])
  have hl : subtotal 31053971293866784343000 24 = 32114261355206013351833 := by decide +kernel
  have hu : subtotal 31053971293866784343100 24 = 32114261355206013351944 := by decide +kernel
  rw [hl,hu] at h
  norm_num [realOf,base] at h ⊢
  constructor <;> linarith only [h]

theorem right_log :
    0.083188374096370811890 ≤ artanh (1/(4*q+1)) ∧
    artanh (1/(4*q+1)) ≤ 0.083188374096370811893 := by
  have hp : 0 < 4*q+1 := by linarith only [pq]
  have h := bracket (x:=1/(4*q+1)) (a:=8299700748181712585300) (b:=8299700748181712585400)
    (by rw [le_div_iff₀ hp]; norm_num [realOf,base]; linarith only [pq])
    (by rw [div_le_iff₀ hp]; norm_num [realOf,base]; linarith only [pq]) (by norm_num [realOf,base])
  have hl : subtotal 8299700748181712585300 24 = 8318837409637081189085 := by decide +kernel
  have hu : subtotal 8299700748181712585400 24 = 8318837409637081189186 := by decide +kernel
  rw [hl,hu] at h
  norm_num [realOf,base] at h ⊢
  constructor <;> linarith only [h]

theorem shift :
    0.3364909922683098376 < artanh s3 + gain ∧
    artanh s3 + gain < 0.3364909922683098378 := by
  obtain ⟨a,b,c,d⟩ := pq
  obtain ⟨l,L⟩ := left_log
  obtain ⟨r,R⟩ := right_log
  have ha := mul_le_mul a l (by norm_num) (by linarith only [a])
  have hb := mul_le_mul b L (by linarith only [l]) (by norm_num)
  have hc := mul_le_mul c r (by norm_num) (by linarith only [c])
  have hd := mul_le_mul d R (by linarith only [r]) (by norm_num)
  have hp : 0 < p+q := by linarith only [a,c]
  have ge : 0.02856596234869271750 < gain ∧ gain < 0.02856596234869271755 := by
    unfold gain
    rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> linarith only [ha,hb,hc,hd,a,b,c,d]
  constructor <;> linarith only [ge,artanh_three]

theorem rank_four :
    0.32434110703282168 < s4 ∧ s4 < 0.32434110703282169 := by
  have hl := (grid 32434110703282168000000 (by norm_num [realOf,base])).2
  have hu := (grid 32434110703282169000000 (by norm_num [realOf,base])).1
  have al : subtotal 32434110703282168000000 24 = 33649099226830982984919 := by decide +kernel
  have au : subtotal 32434110703282169000000 24 = 33649099226830984102483 := by decide +kernel
  rw [al] at hl
  rw [au] at hu
  norm_num [realOf,base] at hl hu
  have ll : artanh 0.32434110703282168 < artanh s3 + gain := by
    norm_num
    linarith only [hl,shift]
  have uu : artanh s3 + gain < artanh 0.32434110703282169 := by
    norm_num
    linarith only [hu,shift]
  have hm : s4 ∈ Set.Ioo (-1) 1 := ⟨neg_one_lt_tanh _,tanh_lt_one _⟩
  have he : artanh s4 = artanh s3 + gain := artanh_tanh _
  rw [← artanh_lt_artanh_iff (by norm_num [Set.mem_Ioo]) hm,
      ← artanh_lt_artanh_iff hm (by norm_num [Set.mem_Ioo]), he]
  exact ⟨ll,uu⟩

theorem negativity_constants :
    0.14927412207635 < s3/2 ∧ s3/2 < 0.14927412207636 ∧
    0.16217055351641 < s4/2 ∧ s4/2 < 0.16217055351642 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [rank_three, rank_four]

end Mediation.Limits
