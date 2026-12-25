import Papers.TrimmedKeyl487.RSKLayerStrict
import Mathlib.Analysis.SpecificLimits.Basic

namespace TrimmedKeyl487
open scoped Classical
open Real
variable {ℓ : ℕ}

theorem rskTailSummable (v : ℕ) : Summable (fun j : ℕ => (1/8 : ℝ)^(v+j)) := by
  simp_rw [pow_add]
  exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/8)
    (by norm_num)).mul_left _

theorem rskTailSeries (v : ℕ) :
    (1/2 : ℝ) * (∑' j : ℕ, (1/8 : ℝ)^(v+j)) = (4/7 : ℝ) * (1/8 : ℝ)^v := by
  simp_rw [pow_add]
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

theorem rskTailConstant (v : ℕ) : (4/7 : ℝ) * (1/8 : ℝ)^v ≤ (1/8 : ℝ)^v :=
  mul_le_of_le_one_left (by positivity) (by norm_num)

end TrimmedKeyl487
