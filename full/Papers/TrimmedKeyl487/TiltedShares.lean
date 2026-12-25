import Papers.TrimmedKeyl487.BalancedScale

open MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem plusShareLaw (n : ℕ) (hs : 0 < s) (hp : isPlane s P) :
    (planeFlagLaw n s P).map (flagShare P) = betaMeasure ((s:ℝ)+n) s := by
  have ha : 0 < (s:ℝ) := by exact_mod_cast hs
  have h := mapScaledBeta (shareContinuous _).measurable (balancedBeta hs hp)
    ha (show 0 < (s:ℝ)+n by positivity) (show 0 < (s:ℝ)+0 by positivity)
    (balancedScalePos n hs).le (balancedCancel n hs)
  simpa only [betaWeight,Real.rpow_natCast,Real.rpow_zero,mul_one,add_zero,
    balancedScale,planeFlagLaw,planeDensity] using h

theorem minusShareLaw (n : ℕ) (hs : 0 < s) (hp : isPlane s P) :
    (planeFlagLaw n s (1-P)).map (flagShare P) = betaMeasure s ((s:ℝ)+n) := by
  have ha : 0 < (s:ℝ) := by exact_mod_cast hs
  have h := mapScaledBeta (shareContinuous _).measurable (balancedBeta hs hp)
    ha (show 0 < (s:ℝ)+0 by positivity) (show 0 < (s:ℝ)+n by positivity)
    (balancedScalePos n hs).le (by rw [betaRatioSymm]; exact balancedCancel n hs)
  rw [complementLaw]
  simpa only [betaWeight,Real.rpow_natCast,Real.rpow_zero,one_mul,add_zero,
    balancedScale] using h

end
end TrimmedKeyl487
