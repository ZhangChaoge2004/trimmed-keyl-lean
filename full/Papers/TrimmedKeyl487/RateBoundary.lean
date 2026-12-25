import Papers.TrimmedKeyl487.RateRoots

namespace TrimmedKeyl487
noncomputable section
variable {P r F : ℝ}

theorem rankLEPrecision (hr : 0 ≤ r) (hf : 0 ≤ F) (hp : 0 < P) :
    rankCost r F P ≤ P ↔ r*F ≤ P := by
  rw [← pow_le_pow_iff_left₀ (show 0 ≤ rankCost r F P from Real.sqrt_nonneg _) hp.le (by decide : 2 ≠ 0),
    rankSquared hr hf hp.le,sq,mul_le_mul_iff_left₀ hp]

theorem precisionLERank (hr : 0 ≤ r) (hf : 0 ≤ F) (hp : 0 < P) :
    P ≤ rankCost r F P ↔ P ≤ r*F := by
  rw [← pow_le_pow_iff_left₀ hp.le (show 0 ≤ rankCost r F P from Real.sqrt_nonneg _) (by decide : 2 ≠ 0),
    rankSquared hr hf hp.le,sq,mul_le_mul_iff_left₀ hp]

theorem saturatedLEPrecision (hf : 0 ≤ F) (hp : 0 < P) :
    saturatedCost F P ≤ P ↔ F^2 ≤ P := by
  have hs : 0 ≤ saturatedCost F P := by unfold saturatedCost; positivity
  rw [← pow_le_pow_iff_left₀ hs hp.le (by decide : 3 ≠ 0),saturatedCubed hf hp.le,
    show P^3 = P*P^2 by ring,mul_le_mul_iff_left₀ (sq_pos_of_pos hp)]

theorem precisionLESaturated (hf : 0 ≤ F) (hp : 0 < P) :
    P ≤ saturatedCost F P ↔ P ≤ F^2 := by
  have hs : 0 ≤ saturatedCost F P := by unfold saturatedCost; positivity
  rw [← pow_le_pow_iff_left₀ hp.le hs (by decide : 3 ≠ 0),saturatedCubed hf hp.le,
    show P^3 = P*P^2 by ring,mul_le_mul_iff_left₀ (sq_pos_of_pos hp)]

theorem rankLESaturated (hr : 0 ≤ r) (hf : 0 < F) (hp : 0 < P) :
    rankCost r F P ≤ saturatedCost F P ↔ r ≤ criticalRank F P := by
  have hs : 0 ≤ saturatedCost F P := by unfold saturatedCost; positivity
  rw [← pow_le_pow_iff_left₀ (show 0 ≤ rankCost r F P from Real.sqrt_nonneg _) hs (by decide : 2 ≠ 0),
    rankSquared hr hf.le hp.le,saturatedSquared hf.le hp.le,mul_assoc r F P,
    mul_le_mul_iff_left₀ (mul_pos hf hp)]

theorem saturatedLERank (hr : 0 ≤ r) (hf : 0 < F) (hp : 0 < P) :
    saturatedCost F P ≤ rankCost r F P ↔ criticalRank F P ≤ r := by
  have hs : 0 ≤ saturatedCost F P := by unfold saturatedCost; positivity
  rw [← pow_le_pow_iff_left₀ hs (show 0 ≤ rankCost r F P from Real.sqrt_nonneg _) (by decide : 2 ≠ 0),
    rankSquared hr hf.le hp.le,saturatedSquared hf.le hp.le,mul_assoc r F P,
    mul_le_mul_iff_left₀ (mul_pos hf hp)]

end
end TrimmedKeyl487
