import Papers.TrimmedKeyl487.ScaledPrecision

namespace TrimmedKeyl487
noncomputable section
variable {K P r F : ℝ}

theorem scaledMinimum {X Y : ℝ} (hk : 1 ≤ K) (hp : 0 ≤ P) (hx : 0 ≤ X)
    (h1 : P ≤ K*X) (h2 : X ≤ K*Y) :
    X ≤ K * (P + min X Y) ∧ P + min X Y ≤ (K+1)*X := by
  have h0 := zero_le_one.trans hk
  have hl : X ≤ K*min X Y := by
    rw [mul_min_of_nonneg _ _ h0]
    exact le_min (le_mul_of_one_le_left hx hk) h2
  exact ⟨hl.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp) h0),
    by linarith [min_le_left X Y]⟩

theorem scaledRank (hk : 1 ≤ K) (hr : 0 ≤ r) (hf : 0 < F) (hp : 0 < P)
    (h : P/F ≤ K*r ∧ r ≤ K*criticalRank F P) :
    rankCost r F P ≤ K * (P + geometry r F P) ∧
      P + geometry r F P ≤ (K+1)*rankCost r F P := by
  have hR : 0 ≤ rankCost r F P := Real.sqrt_nonneg _
  have hS : 0 ≤ saturatedCost F P := by unfold saturatedCost; positivity
  refine scaledMinimum (Y:=saturatedCost F P) hk hp.le hR ?_ ?_
  · refine scaledSquare hk hp.le hR ?_
    rw [rankSquared hr hf.le hp.le,sq,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hf).mp h.1) hp.le
  refine scaledSquare hk hR hS ?_
  rw [rankSquared hr hf.le hp.le,saturatedSquared hf.le hp.le,← mul_assoc K,mul_assoc r]
  exact mul_le_mul_of_nonneg_right h.2 (by positivity)

theorem scaledSaturated (hk : 1 ≤ K) (hr : 0 ≤ r) (hf : 0 < F) (hp : 0 < P)
    (h : Real.sqrt P ≤ K*F ∧ criticalRank F P ≤ K*r) :
    saturatedCost F P ≤ K * (P + geometry r F P) ∧
      P + geometry r F P ≤ (K+1)*saturatedCost F P := by
  have hR : 0 ≤ rankCost r F P := Real.sqrt_nonneg _
  have hS : 0 ≤ saturatedCost F P := by unfold saturatedCost; positivity
  change _ ≤ K * (P + min (rankCost r F P) (saturatedCost F P)) ∧
    P + min (rankCost r F P) (saturatedCost F P) ≤ _
  rw [min_comm]
  refine scaledMinimum hk hp.le hS ?_ ?_
  · refine scaledCube hk hp.le hS ?_
    rw [saturatedCubed hf.le hp.le,show P^3 = P*P^2 by ring,← mul_assoc]
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h.1 2
    rw [Real.sq_sqrt hp.le,mul_pow] at hh
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  refine scaledSquare hk hS hR ?_
  rw [rankSquared hr hf.le hp.le,saturatedSquared hf.le hp.le,mul_assoc r,← mul_assoc K]
  exact mul_le_mul_of_nonneg_right h.2 (by positivity)

end
end TrimmedKeyl487
