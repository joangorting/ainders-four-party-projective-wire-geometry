import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace Discrete
open Real

-- Normalize c-a to 1. Then a=p, b=1+p-w and c=1+p.
theorem acute (p w : ℝ) (hp : 0 ≤ p) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hq : (1+p)^2 ≤ p^2+(1+p-w)^2) : w+√(2*w) ≤ p := by
  have cmp : 0 ≤ p-w := by
    by_contra! h
    have e : (1+p)^2 ≤ (p+(1+p-w))^2 := by
      nlinarith [mul_nonneg hp (show 0 ≤ 1+p-w by linarith)]
    nlinarith [show 0 ≤ 1+p-w by linarith]
  have e := Real.sq_sqrt (show 0 ≤ 2*w by positivity)
  have f : √(2*w) ≤ p-w := by nlinarith
  linarith

-- z is the final coordinate of the most expensive target block.
-- E and S are the leading target and source exponents.
theorem finite_height (p w h z E S : ℝ)
    (hp : w+√(2*w) ≤ p)
    (hz : 1 < z) (hh : z < h) (g : S < E)
    (bound₁ : E-S ≤ w*(z-1)) (bound₂ : E-S ≤ (h-z)*(1-w))
    (base : h*p+z ≤ S) :
    let v := (h-z)/(h-1)
    let L := v*(z-1)
    E * (h*(v+√(2*v))+z) ≤ S * (h*(v+√(2*v))+z+L) := by
  intro v L
  have hh' : 0 < h-1 := by linarith
  have hv : 0 < v := div_pos (by linarith) hh'
  have ve : v*(h-1) = h-z := div_mul_cancel₀ _ hh'.ne'
  let t := (E-S)/(z-1)
  have he : t*(z-1) = E-S := div_mul_cancel₀ _ (by linarith)
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  have tw : t ≤ w := (div_le_iff₀ (by linarith : 0 < z-1)).mpr bound₁
  have tv : t ≤ v := by
    apply le_of_mul_le_mul_right _ hh'
    linarith only [he,ve,bound₂,mul_le_mul_of_nonneg_left tw (sub_nonneg.mpr hh.le)]
  have tr : t*√(2*v) ≤ v*√(2*t) := by
    have e : (t*√(2*v))^2 ≤ (v*√(2*t))^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      linarith only [mul_nonneg (mul_pos ht hv).le (sub_nonneg.mpr tv)]
    exact le_of_sq_le_sq e (by positivity)
  have slope : t*(v+√(2*v)) ≤ v*p := by
    have lt : t+√(2*t) ≤ p := le_trans
      (add_le_add tw (Real.sqrt_le_sqrt (by linarith))) hp
    linarith only [tr,mul_le_mul_of_nonneg_left lt hv.le]
  have ar : t*(h*(v+√(2*v))+z) ≤ v*S := by
    linarith only [mul_le_mul_of_nonneg_left slope (show 0 ≤ h by linarith),
      mul_le_mul_of_nonneg_right tv (show 0 ≤ z by linarith),
      mul_le_mul_of_nonneg_left base hv.le]
  unfold L
  linarith only [mul_le_mul_of_nonneg_right ar (show 0 ≤ z-1 by linarith),
    congrArg (fun x => x*(h*(v+√(2*v))+z)) he]

-- q=128, h=28, k=13, on the 3 by 4 and 4 by 3 rectangles.
def ladder (a b : ℕ) :=
  (2:ℕ)^(2*(b*13+5*15)) +
  ∑ j ∈ Finset.range 13,
    (2^(2*(a*(j+1)+b*(27-j))) + 2^(2*(a*(27-j)+b*j+5)))
def stars (a b : ℕ) := (2:ℕ)^(49*a+7*b) + 2^(14*a+42*b)
def rank (i j : ℕ) := 27*(128:ℕ)^28+128^i+128^j

set_option maxHeartbeats 1000000 in
theorem rectangle_certificate :
    (ladder 4 3 + stars 3 4)^10 < (ladder 3 4 + stars 3 4)^9 ∧
    (ladder 4 3 + stars 4 3)^10 < (ladder 3 4 + stars 4 3)^9 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem ranks_certificate :
    (rank 49 14)^8 < (rank 56 56)^7 ∧
    (rank 7 42)^8 < (rank 49 14)^7 ∧
    (rank 0 0)^8 < (rank 7 42)^7 := by
  decide +kernel

#print axioms acute
#print axioms finite_height
#print axioms rectangle_certificate
#print axioms ranks_certificate
end Discrete
