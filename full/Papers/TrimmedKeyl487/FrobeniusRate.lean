import Papers.TrimmedKeyl487.RateBoundary
import Papers.TrimmedKeyl487.Lower

namespace TrimmedKeyl487
noncomputable section

theorem geometryUnitLower {F P : ℝ} (hf : 1 ≤ F) (hp : 1 ≤ P) :
    Real.sqrt F ≤ geometry 1 F P := by
  have hf' : 0 < F := by linarith
  have hp' : 0 < P := by linarith
  have hc : 1 ≤ criticalRank F P := by
    have hn : 0 ≤ criticalRank F P := by unfold criticalRank; positivity
    rw [← pow_le_pow_iff_left₀ zero_le_one hn (by decide : 3 ≠ 0),
      criticalCubed hf'.le hp'.le,one_pow]
    exact one_le_mul_of_one_le_of_one_le hf hp
  have he := (rankLESaturated zero_le_one hf' hp').mpr hc
  change Real.sqrt F ≤ min (rankCost 1 F P) (saturatedCost F P)
  rw [min_eq_left he,rankCost,one_mul]
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_right hf'.le hp)

theorem frobeniusRate {F L ε : ℝ} (hf : 1 ≤ F) (hl : 1 ≤ L)
    (he : 0 < ε) (he' : ε ≤ 1) :
    Real.sqrt F ≤ TKBounds.rate 1 F L ε := by
  have hf' : 0 ≤ F := by linarith
  have hl' : 0 ≤ L := by linarith
  rw [rateInPrecision zero_le_one hf' hl' he]
  have hp : 1 ≤ L/ε^2 := (one_le_div (by positivity)).mpr
    ((pow_le_one₀ he.le he').trans hl)
  exact (geometryUnitLower hf hp).trans (le_add_of_nonneg_left (by positivity))

end
end TrimmedKeyl487
