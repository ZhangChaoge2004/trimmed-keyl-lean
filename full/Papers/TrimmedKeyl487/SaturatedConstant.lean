import Papers.TrimmedKeyl487.RankBranchConstant

namespace TrimmedKeyl487
variable {N q r F L ε : ℝ}

theorem threeHalvesSqrt (hn : 0 < N) : N^(3/2:ℝ) = N * Real.sqrt N := by
  rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hn,Real.rpow_one,Real.sqrt_eq_rpow]

theorem powerConstant256 : (256:ℝ)^(3/2:ℝ) = 4096 := by
  have hs : Real.sqrt 256 = 16 := by
    rw [show (256:ℝ) = 16^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [threeHalvesSqrt (by norm_num),hs]
  norm_num

theorem saturatedConstant (hr : 0 ≤ r) (hf : 0 ≤ F) (hl : 0 < L) (he : 0 < ε)
    (hb : 256 * TKBounds.rate r F L ε ≤ N) (hs : (F*L/ε^2)^(1/3:ℝ) < r) :
    4096*F*L ≤ N^(3/2:ℝ)*ε^2 := by
  have h := (budgetBranches hr hf hl he hb).2 hs
  have hp : 0 ≤ F*L/ε^2 := by positivity
  have hg := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 3/2)
  rw [Real.mul_rpow (by norm_num) (by positivity),powerConstant256,← Real.rpow_mul hp,
    show (2/3:ℝ)*(3/2) = 1 by norm_num,Real.rpow_one,← mul_div_assoc,
    div_le_iff₀ (sq_pos_of_pos he)] at hg
  simpa only [mul_assoc] using hg

end TrimmedKeyl487
