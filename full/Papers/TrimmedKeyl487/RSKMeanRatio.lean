import Papers.TrimmedKeyl487.RSKMeanExp

namespace TrimmedKeyl487
open scoped Classical
open Real
variable {ℓ : ℕ}

theorem rskMeanRatio (n : ℕ) (c : Composition ℓ) (hl : 0 < ℓ) :
    rskPowerRatio n c ≤ (exp 1 ^ 2 * (n : ℝ) * (c.length : ℝ)^2 / (ℓ : ℝ)^2)^ℓ := by
  rw [rskExpRatio]
  refine (mul_le_mul_of_nonneg_left (rskMeanBound c hl) (by positivity)).trans_eq ?_
  rw [← mul_pow,div_pow,← mul_div_assoc]

end TrimmedKeyl487
