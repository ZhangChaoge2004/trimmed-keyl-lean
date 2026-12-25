import Papers.TrimmedKeyl487.TrimCost
import Papers.TrimmedKeyl487.DiscardNorm

namespace TrimmedKeyl487
noncomputable section

theorem dimensionCost (k : ℕ) :
    ((k+trimCount k).choose (trimCount k):ℝ) ≤ Real.exp (trimCost*k) := by
  refine (chooseTrim k (trimCount k)).trans ?_
  have hw := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10000 + 1)
    (Real.add_one_le_exp (1/10000)) k
  refine (mul_le_mul_of_nonneg_right hw (by positivity : (0:ℝ) ≤ 10001^trimCount k)).trans ?_
  have hr : (10001:ℝ)^trimCount k = Real.exp ((trimCount k:ℝ) * Real.log 10001) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [hr,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,trimCostFormula]
  have hh : (trimCount k : ℝ) ≤ 1/10000 * k := Nat.floor_le (by positivity)
  linarith [mul_le_mul_of_nonneg_right hh (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 10001))]

theorem dimVsBook {k H : ℕ} (hk : 94 ≤ k)
    (hH : (1/2:ℝ) * Real.exp (k/64) ≤ H) :
    ((k+trimCount k).choose (trimCount k):ℝ) / H ≤ 2 / Real.exp (136535/100000) := by
  refine (div_le_div₀ (Real.exp_pos _).le (dimensionCost k) (by positivity) hH).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),← Real.exp_add]
  have h : trimCost * k + 136535 / 100000 ≤ (k:ℝ) / 64 := by
    have hk' : (94:ℝ) ≤ k := by exact_mod_cast hk
    linarith [mul_le_mul_of_nonneg_right trimCostBounds.1.le (Nat.cast_nonneg k)]
  exact (Real.exp_le_exp.mpr h).trans_eq (by ring)

end
end TrimmedKeyl487
