import Papers.TrimmedKeyl487.BatchScale

namespace TrimmedKeyl487
noncomputable section
variable {r F P L : ℝ}

theorem batchSaturated (hr : 0 ≤ r) (hf : 0 < F) (hp : 0 < P) (hl : 1 ≤ L)
    (hk : criticalRank F P ≤ r) :
    batchScale r F P L = P + L^(1/3:ℝ) * saturatedCost F P ∧
    P + geometry r F P ≤ batchScale r F P L ∧
    batchScale r F P L ≤ L^(1/3:ℝ) * (P + geometry r F P) ∧
    (Real.sqrt P ≤ F →
      L^(1/3:ℝ) * (P + geometry r F P) ≤ 2 * batchScale r F P L) := by
  have hx : L^(1/3:ℝ) ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hs := (saturatedLERank hr hf hp).mpr hk
  have hu : 1 ≤ L^(1/3:ℝ) := Real.one_le_rpow hl (by norm_num)
  have hv : 0 ≤ saturatedCost F P := by unfold saturatedCost; positivity
  have hb := mul_le_mul hx hs hv (Real.sqrt_nonneg _)
  rw [batchScale,min_eq_right hb,(rankTransition hr hf hp).2.1.mpr hk]
  refine ⟨rfl,?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hu hv]
  · linarith [mul_le_mul_of_nonneg_right hu hp.le]
  · intro h
    have hlp := ((saturatedRegion hr hf hp).mpr ⟨h,hk⟩).1
    linarith [mul_le_mul_of_nonneg_left hlp (zero_le_one.trans hu)]

theorem batchLowLog (hr : 0 ≤ r) (hf : 0 < F) (hp : 0 < P) (hl : 0 < L)
    (hu : L < 1) (hk : criticalRank F P ≤ r) :
    batchScale r F P L < P + geometry r F P := by
  have hx := Real.rpow_lt_one hl.le hu (by norm_num : (0:ℝ) < 1/3)
  have hs : 0 < saturatedCost F P := by unfold saturatedCost; positivity
  rw [batchScale,(rankTransition hr hf hp).2.1.mpr hk]
  exact add_lt_add_right (lt_of_le_of_lt (min_le_right _ _)
    ((mul_lt_mul_of_pos_right hx hs).trans_eq (one_mul _))) _

end
end TrimmedKeyl487
