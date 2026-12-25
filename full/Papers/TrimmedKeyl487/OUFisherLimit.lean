import Papers.TrimmedKeyl487.OUIncreasing
import Papers.TrimmedKeyl487.OUScoreIntegral

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c s t κ : ℝ}

theorem boundedFisherSpace (hh : BoundedWeight h B)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (ht : 0 < t) :
    Integrable (fisherPoint (timeOU t h)) (stdGaussian E) ∧
      Tendsto (fun n => fisher (timeOU t (shiftDensity (ouOffset n) h))) atTop
        (𝓝 (fisher (timeOU t h))) := by
  simp_rw [timeOUShift hh]
  have hb := timeOUBounded hh t
  refine increasingIntegralFinite (offsetPointIntegrable hh ht) ?_
    (Eventually.of_forall (fisherPointIncreasing hb)) (Eventually.of_forall (fisherPointTendsto hb))
    (offsetPointBound hh hm ht)
  intro n
  have hw := (shiftDensityBounds hb (ouOffsetPositive n).le).1
  exact Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (hw.lo x)

theorem boundedFisherRate (hh : BoundedWeight h B)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (ht : 0 < t) :
    fisher (timeOU t h) ≤ (max B 1)^2 / t :=
  le_of_tendsto' (boundedFisherSpace hh hm ht).2 fun n => shiftFisherBound hh hm ht (ouOffsetPositive n)

theorem boundedFisherShift (hh : BoundedWeight h B)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (hs : 0 < s) (ht : 0 ≤ t) :
    fisher (timeOU (t+s) h) ≤ Real.exp (-2*t) * fisher (timeOU s h) := by
  refine le_of_tendsto_of_tendsto' (boundedFisherSpace hh hm (add_pos_of_nonneg_of_pos ht hs)).2
    ((boundedFisherSpace hh hm hs).2.const_mul _) fun n => ?_
  obtain ⟨hb,hf⟩ := shiftDensityBounds hh (ouOffsetPositive n).le
  exact fisherShift hb hs ht (by have := ouOffsetPositive n; positivity : 0 < ouOffset n/(1+ouOffset n)) hf

end
end TrimmedKeyl487
