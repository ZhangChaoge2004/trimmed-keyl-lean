import Papers.TrimmedKeyl487.OUIntegralShift

open MeasureTheory ProbabilityTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c D t s κ : ℝ}

theorem ouFisherChain (hh : PositiveC1 h B c D)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (ht : 0 ≤ t) :
    weightEntropy (stdGaussian E) (timeOU t h) =
      (∫ u in Ioi 0, fisher (timeOU t (timeOU u h))) ∧
    (∫ u in Ioi 0, fisher (timeOU t (timeOU u h))) ≤
      Real.exp (-2*t) * (∫ u in Ioi 0, fisher (timeOU u h)) ∧
    Real.exp (-2*t) * (∫ u in Ioi 0, fisher (timeOU u h)) =
      Real.exp (-2*t) * weightEntropy (stdGaussian E) h ∧
    Real.exp (-2*t) * weightEntropy (stdGaussian E) h ≤
      Real.exp (-2*t) * Real.log (∫ x, h x^2 ∂stdGaussian E) :=
  ⟨(shiftedFisherTime hh hm ht).2,fisherIntegralEstimate hh hm ht,
    congrArg (Real.exp (-2*t) * ·) (fisherTimeIntegral hh hm),
    mul_le_mul_of_nonneg_left (weightEntropyLeLogSecond hh.bounded hm) (Real.exp_pos _).le⟩

theorem ouByDissipation (hh : PositiveC1 h B c D) (hm : (∫ x, h x ∂stdGaussian E) = 1)
    (ht : 0 ≤ t) : ouEntropyBound t h := by
  obtain ⟨h1,h2,h3,h4⟩ := ouFisherChain hh hm ht
  exact ⟨le_trans h1.le (h2.trans h3.le),h4⟩

theorem regularByDissipation (hh : BoundedWeight h B) (hm : (∫ x, h x ∂stdGaussian E) = 1)
    (hs : 0 < s) (hk : 0 < κ) (ht : 0 ≤ t) : ouEntropyBound t (ouRegular h (s,κ)) := by
  have hb := (shiftDensityBounds hh hk.le).1
  exact ouByDissipation (regularPositiveC1 hh hs hk)
    ((timeOUMass hb hs.le).trans (shiftDensityMass hh hm hk.le)) ht

theorem boundedByDissipation (hh : BoundedWeight h B)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (ht : 0 ≤ t) : ouEntropyBound t h := by
  refine ouPassLimit hh hm ht ?_
  filter_upwards [regularPositiveParams] with p hp
  exact regularByDissipation hh hm hp.1 hp.2 ht

end
end TrimmedKeyl487
