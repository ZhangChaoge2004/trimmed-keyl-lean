import Papers.TrimmedKeyl487.RSKLogProduct

namespace TrimmedKeyl487
open scoped Classical
open Real
variable {ℓ : ℕ}

theorem rskExpRatio (n : ℕ) (c : Composition ℓ) :
    rskPowerRatio n c = (exp 1 ^ 2 * (n : ℝ))^ℓ * exp (-2 * rskLogSum c) := by
  rw [rskPowerRatio,rskBlockProduct,div_pow,div_div_eq_mul_div,mul_pow,← pow_mul,
    mul_comm ℓ 2,pow_mul,neg_mul,exp_neg,two_mul,exp_add,← sq,div_eq_mul_inv]
  ring

end TrimmedKeyl487
