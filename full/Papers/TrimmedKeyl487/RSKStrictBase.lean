import Papers.TrimmedKeyl487.RSKLayerProb

namespace TrimmedKeyl487
open scoped Classical
open Real
variable {ℓ : ℕ}

theorem rskStrictBase (n K : ℕ) (hk : 4 * exp 1 * sqrt n ≤ (K : ℝ)) :
    2 * rskTailBase n K < 1 / 8 := by
  have hlt : 4 * exp 1 * sqrt n < (K : ℝ) + 1 := lt_add_of_le_of_pos hk zero_lt_one
  have hs := pow_lt_pow_left₀ hlt (by positivity) (show 2 ≠ 0 by decide)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow] at hs
  rw [rskTailBase,← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem rskCutoffStrict {n d : ℕ} (h : cutoff d n < d) :
    2 * rskTailBase n (cutoff d n) < 1 / 8 := by
  apply rskStrictBase
  have he : cutoff d n = ⌈4 * exp 1 * sqrt n⌉₊ := by unfold cutoff at *; omega
  rw [he]
  exact Nat.le_ceil _

end TrimmedKeyl487
