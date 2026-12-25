import Papers.TrimmedKeyl487.OUFisherLimit

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c s t κ : ℝ}

omit [BorelSpace E] in
theorem offsetMeanGap (hh : BoundedWeight h B) :
    Tendsto (fun n => meanGap (stdGaussian E) (shiftDensity (ouOffset n) h) h) atTop (𝓝 0) := by
  have hu := ouOffsetLimit.mul_const (1+B)
  rw [zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · exact fun n => integral_nonneg fun _ => norm_nonneg _
  exact fun n => shiftGapBound _ hh (ouOffsetPositive n).le

omit [BorelSpace E] in
theorem offsetEntropyLimit (hh : BoundedWeight h B) :
    Tendsto (fun n => weightEntropy (stdGaussian E) (shiftDensity (ouOffset n) h)) atTop
      (𝓝 (weightEntropy (stdGaussian E) h)) :=
  meanTestLimit (ouEnlargeWeight hh)
    (Eventually.of_forall fun n => (shiftDensityBounds hh (ouOffsetPositive n).le).1)
    (offsetMeanGap hh) Real.continuous_mul_log

theorem offsetTimeBound (hh : BoundedWeight h B) (hm : (∫ x, h x ∂stdGaussian E) = 1)
    (n : ℕ) :
    (∫ s in Ioi 0, fisher (timeOU s (shiftDensity (ouOffset n) h))) ≤ (max B 1)^2 := by
  rw [(shiftIntegral hh (ouOffsetPositive n) hm).2]
  exact weightEntropyUpper (shiftDensityBounds hh (ouOffsetPositive n).le).1 _

end
end TrimmedKeyl487
