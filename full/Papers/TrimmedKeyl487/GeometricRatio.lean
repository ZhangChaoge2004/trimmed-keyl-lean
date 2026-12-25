import Papers.TrimmedKeyl487.LowerRate

namespace TrimmedKeyl487

theorem geometricRatio {r F L ε : ℝ} (hr : 0 ≤ r) (hF : 0 ≤ F) (hL : 0 < L) (he : 0 < ε) :
    geometry r F (L/ε^2) / (L/ε^2) =
      min (ε * Real.sqrt (r*F/L)) ((ε^2*F^2/L)^(1/3:ℝ)) := by
  have hp : 0 < L/ε^2 := by positivity
  rw [geometry,← min_div_div_right hp.le]
  congr 1
  · apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [div_pow,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  · apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [div_pow,← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity)]
    norm_num
    field_simp

theorem precisionRatio {r F L ε : ℝ} (hr : 0 ≤ r) (hF : 0 ≤ F) (hL : 0 < L) (he : 0 < ε)
    (hl : (1/10^12)*ε^2*F*min r F < L) :
    min (ε * Real.sqrt (r*F/L)) ((ε^2*F^2/L)^(1/3:ℝ)) ≤
      max ((1/10^12:ℝ)^(-1/2:ℝ)) ((1/10^12:ℝ)^(-1/3:ℝ)) := by
  have hh : F * min r F ≤ 10^12 * (L/ε^2) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have h1 : (1/10^12:ℝ)^(-1/2:ℝ) = 10^6 := by
    rw [show (-1/2:ℝ) = -(1/2) by norm_num,Real.rpow_neg (by norm_num),← Real.sqrt_eq_rpow]
    norm_num [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)]
    rw [show (1000000000000:ℝ) = 1000000^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [← geometricRatio hr hF hL he,h1]
  exact ((div_le_iff₀ (by positivity)).mpr
    (precisionDominates (by positivity) hr hF hh)).trans (le_max_left _ _)

theorem rootAtRank {u R : ℝ} (hR : 0 < R) (hRu : R ≤ u) :
    min (u^3/R) (Real.sqrt (R*u^3)) = Real.sqrt (R*u^3) := by
  have hu := hR.trans_le hRu
  apply min_eq_right
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_pow]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hRu 3) (pow_nonneg hu.le 3)]

end TrimmedKeyl487
