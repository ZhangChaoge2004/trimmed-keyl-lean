import Papers.TrimmedKeyl487.OUEntropyEnds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory ProbabilityTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c D t : ℝ}

theorem fisherTimeIntegrable (hh : PositiveC1 h B c D) (hm : (∫ x, h x ∂stdGaussian E) = 1) :
    IntegrableOn (fun s => fisher (timeOU s h)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (pathRight hh.bounded) (pathDiff hh) (pathNonnegative hh)
    (pathFar hh hm)

theorem fisherTimeIntegral (hh : PositiveC1 h B c D) (hm : (∫ x, h x ∂stdGaussian E) = 1) :
    (∫ s in Ioi 0, fisher (timeOU s h)) = weightEntropy (stdGaussian E) h := by
  have he := integral_Ioi_of_hasDerivAt_of_nonneg (pathRight hh.bounded) (pathDiff hh)
    (pathNonnegative hh) (pathFar hh hm)
  simpa only [negativeEntropyPath,timeOUZero,zero_sub,neg_neg] using he

theorem positiveC1Time (hh : PositiveC1 h B c D) (ht : 0 ≤ t) :
    ∃ D' : ℝ, PositiveC1 (timeOU t h) B c D' := by
  rcases ht.eq_or_lt with h0|hp
  · rw [← h0,timeOUZero]
    exact ⟨D,hh⟩
  exact ⟨_,evolvedPositiveC1 hh hp⟩

end
end TrimmedKeyl487
