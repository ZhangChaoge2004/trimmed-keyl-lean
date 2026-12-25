import Papers.TrimmedKeyl487.HeightRatio

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n h K j : ℕ}

theorem heightOffset (hk : 0 < K) (j : ℕ) :
    ((K:ℝ)/(K+j))^(K+j) ≤ (1/2:ℝ)^j := by
  have hp : (0:ℝ) < K+j := by positivity
  have he : (K:ℝ)/(K+j) ≤ Real.exp ((K:ℝ)/(K+j)-1) := by
    linarith [Real.add_one_le_exp ((K:ℝ)/(K+j)-1)]
  apply (pow_le_pow_left₀ (by positivity) he (K+j)).trans
  rw [← Real.exp_nat_mul,Nat.cast_add,
    show ((K:ℝ)+j) * ((K:ℝ)/(K+j)-1) = -(j:ℝ) by field_simp; ring,
    Real.exp_neg,show (j:ℝ) = (j:ℝ)*1 by ring,Real.exp_nat_mul,← inv_pow]
  have ha : (Real.exp 1)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
  exact pow_le_pow_left₀ (by positivity) ha _

end
end TrimmedKeyl487
