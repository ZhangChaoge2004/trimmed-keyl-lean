import Papers.TrimmedKeyl487.HeightConfidence

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n h K j : ℕ}

theorem heightSeparation {k : ℕ} {c B : ℝ} (hk : 9 ≤ k) (hc : 0 < c) (hb : 0 < B)
    (hl : max B c⁻¹ < Real.log k) :
    B * Real.sqrt ((k^4:ℕ):ℝ) < Real.log (1 / heightFailure k) ∧
    Real.log (1 / heightFailure k) < ((k^4:ℕ):ℝ) ∧
    ((k^3:ℕ):ℝ) < c * (Real.sqrt ((k^4:ℕ):ℝ) + Real.log (1 / heightFailure k)) := by
  have hk' : (9:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  obtain ⟨hb',hc'⟩ := max_lt_iff.mp hl
  have hu : 1 < c * Real.log k := (div_lt_iff₀' hc).mp (by rwa [one_div])
  rw [heightFailureLog]
  push_cast
  rw [show (k:ℝ)^4 = ((k:ℝ)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  have hs : (k:ℝ)^2 ≤ (k:ℝ)^3 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  refine ⟨?_,?_,?_⟩
  · rw [mul_comm B]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hs hb' hb.le (by positivity)
  · have hu' : Real.log k < (k:ℝ) := by linarith [Real.log_le_sub_one_of_pos hp]
    exact (mul_lt_mul_of_pos_left hu' (by positivity : (0:ℝ) < (k:ℝ)^3)).trans_eq (by ring)
  · have hh := mul_lt_mul_of_pos_left hu (by positivity : (0:ℝ) < (k:ℝ)^3)
    linarith [mul_nonneg hc.le (sq_nonneg (k:ℝ))]

end
end TrimmedKeyl487
