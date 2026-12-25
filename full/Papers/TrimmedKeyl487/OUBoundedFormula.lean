import Papers.TrimmedKeyl487.OUBoundedShift
import Papers.TrimmedKeyl487.OUPointPositive

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c s t κ : ℝ}

theorem boundedOUFull (hh : BoundedWeight h B)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (ht : 0 ≤ t) :
    (∀ u : ℝ, 0 < u → ∀ x : E, 0 < timeOU u h x ∧ 0 < timeOU t (timeOU u h) x) ∧
    IntegrableOn (fun u => fisher (timeOU t (timeOU u h))) (Ioi 0) ∧
    IntegrableOn (fun u => fisher (timeOU u h)) (Ioi 0) ∧
    weightEntropy (stdGaussian E) (timeOU t h) =
      (∫ u in Ioi 0, fisher (timeOU t (timeOU u h))) ∧
    (∫ u in Ioi 0, fisher (timeOU t (timeOU u h))) ≤
      Real.exp (-2*t) * (∫ u in Ioi 0, fisher (timeOU u h)) ∧
    Real.exp (-2*t) * (∫ u in Ioi 0, fisher (timeOU u h)) =
      Real.exp (-2*t) * weightEntropy (stdGaussian E) h ∧
    Real.exp (-2*t) * weightEntropy (stdGaussian E) h ≤
      Real.exp (-2*t) * Real.log (∫ x, h x^2 ∂stdGaussian E) := by
  obtain ⟨hi,he⟩ := boundedFisherTime hh hm
  obtain ⟨hj,hf⟩ := boundedShiftedTime hh hm ht
  refine ⟨?_,hj,hi,hf,boundedShiftedLe hh hm ht,congrArg (Real.exp (-2*t) * ·) he,
    mul_le_mul_of_nonneg_left (weightEntropyLeLogSecond hh hm) (Real.exp_pos _).le⟩
  intro u hu x
  rw [timeOUAdd hh ht hu.le]
  exact ⟨ouPositiveSmoothing hh hm hu x,ouPositiveSmoothing hh hm (add_pos_of_nonneg_of_pos ht hu) x⟩

end
end TrimmedKeyl487
