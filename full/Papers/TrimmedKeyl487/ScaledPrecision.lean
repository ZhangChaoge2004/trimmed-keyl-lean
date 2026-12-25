import Papers.TrimmedKeyl487.RateBoundary

namespace TrimmedKeyl487
noncomputable section
variable {K P r F : ℝ}

theorem scaledSquare {x y : ℝ} (hk : 1 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^2 ≤ K * y^2) : x ≤ K*y := by
  have hk0 := zero_le_one.trans hk
  rw [← pow_le_pow_iff_left₀ hx (mul_nonneg hk0 hy) (by decide : 2 ≠ 0),mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

theorem scaledCube {x y : ℝ} (hk : 1 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^3 ≤ K^2*y^3) : x ≤ K*y := by
  have hk0 := zero_le_one.trans hk
  rw [← pow_le_pow_iff_left₀ hx (mul_nonneg hk0 hy) (by decide : 3 ≠ 0),mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk (by decide : 2 ≤ 3)) (by positivity))

theorem scaledPrecision (hk : 1 ≤ K) (hr : 0 ≤ r) (hf : 0 ≤ F) (hp : 0 < P)
    (h : r*F ≤ K*P ∨ F ≤ K*Real.sqrt P) :
    P ≤ K * (P + geometry r F P) ∧ P + geometry r F P ≤ (K+1)*P := by
  have hn : 0 ≤ geometry r F P := by unfold geometry; positivity
  have hs : geometry r F P ≤ K*P := by
    change min (rankCost r F P) (saturatedCost F P) ≤ K*P
    rcases h with h|h
    · apply (min_le_left _ _).trans
      refine scaledSquare hk (show 0 ≤ rankCost r F P from Real.sqrt_nonneg _) hp.le ?_
      rw [rankSquared hr hf hp.le,sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right h hp.le
    apply (min_le_right _ _).trans
    refine scaledCube hk (show 0 ≤ saturatedCost F P by unfold saturatedCost; positivity) hp.le ?_
    rw [saturatedCubed hf hp.le,show P^3 = P*P^2 by ring,← mul_assoc]
    have hh := pow_le_pow_left₀ hf h 2
    rw [mul_pow,Real.sq_sqrt hp.le] at hh
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  exact ⟨(le_add_of_nonneg_right hn).trans (le_mul_of_one_le_left (by positivity) hk),by linarith⟩

end
end TrimmedKeyl487
