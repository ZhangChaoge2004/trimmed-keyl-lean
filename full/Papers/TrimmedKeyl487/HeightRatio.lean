import Papers.TrimmedKeyl487.TallRatio
import Mathlib.Analysis.Complex.ExponentialBounds

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n h K j : ℕ}

def heightBase (n K : ℕ) : ℝ := Real.exp 1 ^ 2 * n / (K:ℝ)^2

theorem heightBaseNonneg (n K : ℕ) : 0 ≤ heightBase n K := by
  unfold heightBase
  positivity

theorem heightRatio (n : ℕ) (hh : 0 < h) :
    (n.choose h : ℝ) / h.factorial ≤ heightBase n h ^ h := by
  have he : (n:ℝ) = heightBase n h * ((h:ℝ) / Real.exp 1)^2 := by
    unfold heightBase
    field_simp
  refine (div_le_div_of_nonneg_right (Nat.choose_le_pow_div h n) (by positivity)).trans ?_
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity),mul_assoc,← pow_two]
  calc
    (n:ℝ)^h = heightBase n h ^ h * (((h:ℝ)/Real.exp 1)^h)^2 := by
      rw [← pow_mul,mul_comm h 2,pow_mul,← mul_pow,← he]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (factorialLower h) 2)
      (pow_nonneg (heightBaseNonneg _ _) _)

end
end TrimmedKeyl487
