import Papers.TrimmedKeyl487.LowerRate

namespace TrimmedKeyl487
noncomputable section
variable {P r F : ℝ}

def criticalRank (F P : ℝ) := (F*P)^(1/3:ℝ)

def rankCost (r F P : ℝ) := Real.sqrt (r*F*P)

def saturatedCost (F P : ℝ) := (F*P)^(2/3:ℝ)

theorem criticalCubed (hf : 0 ≤ F) (hp : 0 ≤ P) : (criticalRank F P)^3 = F*P := by
  rw [criticalRank,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem criticalSquared (hf : 0 ≤ F) (hp : 0 ≤ P) :
    (criticalRank F P)^2 = saturatedCost F P := by
  rw [criticalRank,saturatedCost,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem saturatedSquared (hf : 0 ≤ F) (hp : 0 ≤ P) :
    (saturatedCost F P)^2 = criticalRank F P * (F*P) := by
  rw [← criticalSquared hf hp,← criticalCubed hf hp]
  ring

theorem saturatedCubed (hf : 0 ≤ F) (hp : 0 ≤ P) :
    (saturatedCost F P)^3 = F^2*P^2 := by
  rw [saturatedCost,← Real.rpow_mul_natCast (by positivity)]
  norm_num [mul_pow]

theorem rankSquared (hr : 0 ≤ r) (hf : 0 ≤ F) (hp : 0 ≤ P) :
    rankCost r F P ^ 2 = r * F * P := Real.sq_sqrt (by positivity)

theorem zeroBudget (r P : ℝ) :
    rankCost r 0 P = 0 ∧ saturatedCost 0 P = 0 ∧ criticalRank 0 P = 0 ∧
      geometry r 0 P = 0 := by
  norm_num [rankCost,saturatedCost,criticalRank,geometry,Real.zero_rpow]

end
end TrimmedKeyl487
