import Papers.TrimmedKeyl487.HeightOffset

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n h K j : ℕ}

theorem heightGeometric (hk : 0 < K) (hb : heightBase n K ≤ 1) (j : ℕ) :
    (n.choose (K+j) : ℝ) / (K+j).factorial ≤ heightBase n K ^ K * (1/2:ℝ)^j := by
  apply (heightRatio n (show 0 < K+j by omega)).trans
  have he : heightBase n (K+j) = heightBase n K * ((K:ℝ)/(K+j))^2 := by
    unfold heightBase
    rw [Nat.cast_add]
    field_simp
  rw [he,mul_pow,← pow_mul,mul_comm 2 (K+j),pow_mul]
  apply mul_le_mul (pow_le_pow_of_le_one (heightBaseNonneg n K) hb (by omega)) _
    (sq_nonneg _) (pow_nonneg (heightBaseNonneg n K) _)
  exact (pow_le_pow_left₀ (by positivity) (heightOffset hk j) 2).trans
    (pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by decide))

end
end TrimmedKeyl487
