import Papers.TrimmedKeyl487.RSKStrictBase

namespace TrimmedKeyl487
open scoped Classical
open Real
variable {ℓ : ℕ}

theorem rskLayerStrict {n K ℓ : ℕ} (hp : 0 < ℓ) (h : 2 * rskTailBase n K < 1 / 8) :
    (2 : ℝ)^(ℓ-1) * rskTailBase n K ^ ℓ < (1/2:ℝ) * (1/8:ℝ)^ℓ := by
  have he := pow_lt_pow_left₀ h (mul_nonneg (by norm_num) (rskTailBaseNonneg n K)) hp.ne'
  rw [mul_pow] at he
  have hf : (2 : ℝ)^ℓ = 2 * 2^(ℓ-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hp]
  rw [hf] at he
  linarith

end TrimmedKeyl487
