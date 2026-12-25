import Papers.TrimmedKeyl487.RSKJensen

namespace TrimmedKeyl487
open scoped Classical
open Real
variable {ℓ : ℕ}

theorem rskMeanExp (c : Composition ℓ) (hl : 0 < ℓ) :
    exp (-2 * ((ℓ : ℝ) * log ((ℓ : ℝ) / c.length))) =
      (((c.length : ℝ) / ℓ)^2)^ℓ := by
  have hb : 0 < (c.length : ℝ) := Nat.cast_pos.mpr (c.length_pos_iff.mpr hl)
  rw [neg_mul,exp_neg,two_mul,exp_add,exp_nat_mul,exp_log (by positivity),← sq,← inv_pow,← inv_pow,
    inv_div,← pow_mul,mul_comm ℓ 2,pow_mul]

theorem rskMeanBound (c : Composition ℓ) (hl : 0 < ℓ) :
    exp (-2 * rskLogSum c) ≤ (((c.length : ℝ) / ℓ)^2)^ℓ := by
  rw [← rskMeanExp c hl,Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (rskJensen c hl) (by norm_num)

end TrimmedKeyl487
