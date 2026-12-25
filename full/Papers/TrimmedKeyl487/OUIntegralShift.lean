import Papers.TrimmedKeyl487.OUFisherIntegral

open MeasureTheory ProbabilityTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c D t : ℝ}

theorem fisherCommuteAE (hh : BoundedWeight h B) (ht : 0 ≤ t) :
    (fun s => fisher (timeOU t (timeOU s h))) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun s => fisher (timeOU s (timeOU t h))) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 ≤ s := le_of_lt hs
  rw [timeOUAdd hh ht hs0,timeOUAdd hh hs0 ht,add_comm t s]

theorem shiftedFisherTime (hh : PositiveC1 h B c D)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (ht : 0 ≤ t) :
    IntegrableOn (fun s => fisher (timeOU t (timeOU s h))) (Ioi 0) ∧
      weightEntropy (stdGaussian E) (timeOU t h) =
        ∫ s in Ioi 0, fisher (timeOU t (timeOU s h)) := by
  obtain ⟨_,hu⟩ := positiveC1Time hh ht
  have h1 := (timeOUMass hh.bounded ht).trans hm
  have he := fisherCommuteAE hh.bounded ht
  exact ⟨(integrable_congr he).mpr (fisherTimeIntegrable hu h1),
    (fisherTimeIntegral hu h1).symm.trans (integral_congr_ae he.symm)⟩

theorem fisherIntegralEstimate (hh : PositiveC1 h B c D)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (ht : 0 ≤ t) :
    (∫ s in Ioi 0, fisher (timeOU t (timeOU s h))) ≤
      Real.exp (-2*t) * ∫ s in Ioi 0, fisher (timeOU s h) := by
  rw [← integral_const_mul]
  refine integral_mono_ae (shiftedFisherTime hh hm ht).1
    ((fisherTimeIntegrable hh hm).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact fisherContraction (evolvedPositiveC1 hh hs) ht

end
end TrimmedKeyl487
