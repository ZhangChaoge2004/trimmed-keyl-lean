import Papers.TrimmedKeyl487.OUPointLimit
import Papers.TrimmedKeyl487.OUDissipation

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c D : ℝ}

def negativeEntropyPath (h : E → ℝ) (s : ℝ) :=
  -weightEntropy (stdGaussian E) (timeOU s h)

theorem pathRight (hh : BoundedWeight h B) :
    ContinuousWithinAt (negativeEntropyPath h) (Ici 0) 0 := by
  have hm := meanTestLimit hh (k := fun s => timeOU s h)
    (Eventually.of_forall (timeOUBounded hh)) (timeOUApprox hh) Real.continuous_mul_log
  unfold ContinuousWithinAt
  simp only [negativeEntropyPath,timeOUZero]
  exact hm.neg

theorem pathDiff (hh : PositiveC1 h B c D) (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) :
    HasDerivAt (negativeEntropyPath h) (fisher (timeOU s h)) s := by
  simpa only [neg_neg,negativeEntropyPath] using! (ouEntropyDissipation hh hs).neg

theorem pathNonnegative (hh : PositiveC1 h B c D) (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) :
    0 ≤ fisher (timeOU s h) :=
  integral_nonneg (fisherBound (evolvedPositiveC1 hh hs)).lo

theorem pathFar (hh : PositiveC1 h B c D) (hm : (∫ x, h x ∂stdGaussian E) = 1) :
    Tendsto (negativeEntropyPath h) atTop (𝓝 0) := by
  simpa only [neg_zero] using! (ouFarEntropy hh.bounded hh.smooth.continuous hm).neg

end
end TrimmedKeyl487
