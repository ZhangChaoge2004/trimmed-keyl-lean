import Papers.TrimmedKeyl487.RSKMeanRatio

namespace TrimmedKeyl487
open scoped Classical
open Real
variable {ℓ : ℕ}

noncomputable def rskTailBase (n K : ℕ) : ℝ := exp 1 ^ 2 * (n : ℝ) / ((K : ℝ)+1)^2

theorem rskTailBaseNonneg (n K : ℕ) : 0 ≤ rskTailBase n K := by
  unfold rskTailBase
  positivity

theorem rskBaseBound (n K : ℕ) (c : Composition ℓ) (hl : 0 < ℓ)
    (hk : c.length * (K+1) ≤ ℓ) :
    (exp 1 ^ 2 * (n : ℝ) * (c.length : ℝ)^2 / (ℓ : ℝ)^2)^ℓ ≤ (rskTailBase n K)^ℓ := by
  have he : (c.length : ℝ) * ((K : ℝ)+1) ≤ ℓ := by exact_mod_cast hk
  have hf := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow] at hf
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [rskTailBase,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

end TrimmedKeyl487
