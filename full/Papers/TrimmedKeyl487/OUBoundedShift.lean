import Papers.TrimmedKeyl487.OUBoundedTime

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c s t κ : ℝ}

theorem boundedShiftedTime (hh : BoundedWeight h B)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (ht : 0 ≤ t) :
    IntegrableOn (fun s => fisher (timeOU t (timeOU s h))) (Ioi 0) ∧
      weightEntropy (stdGaussian E) (timeOU t h) =
        ∫ s in Ioi 0, fisher (timeOU t (timeOU s h)) := by
  have he := fisherCommuteAE hh ht
  obtain ⟨hi,hf⟩ := boundedFisherTime (timeOUBounded hh t) ((timeOUMass hh ht).trans hm)
  exact ⟨(integrable_congr he).mpr hi,hf.symm.trans (integral_congr_ae he.symm)⟩

theorem boundedShiftedLe (hh : BoundedWeight h B)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (ht : 0 ≤ t) :
    (∫ s in Ioi 0, fisher (timeOU t (timeOU s h))) ≤
      Real.exp (-2*t) * ∫ s in Ioi 0, fisher (timeOU s h) := by
  rw [← integral_const_mul]
  refine integral_mono_ae (boundedShiftedTime hh hm ht).1
    ((boundedFisherTime hh hm).1.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  rw [timeOUAdd hh ht hs'.le]
  exact boundedFisherShift hh hm hs' ht

end
end TrimmedKeyl487
