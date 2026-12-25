import Papers.TrimmedKeyl487.OUPositive

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c D : ℝ}

theorem ouDerivCommute (hh : PositiveC1 h B c D) (t : ℝ) (x : E) :
    fderiv ℝ (timeOU t h) x =
      Real.exp (-t) • (∫ z, fderiv ℝ h (ouPoint t x z) ∂stdGaussian E) := by
  let a := Real.exp (-t)
  let μ := stdGaussian E
  have hi := ouDerivIntegrable hh t x
  have he : timeOU t h = fun y => ∫ z, h (ouPoint t y z) ∂μ :=
    funext (timeOUFormula t h)
  rw [he,← integral_smul]
  apply HasFDerivAt.fderiv
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y z => h (ouPoint t y z)) (F' := fun y z => a • fderiv ℝ h (ouPoint t y z))
    (s := Set.univ) (bound := fun _ => ‖a‖*D) univ_mem
    (Eventually.of_forall fun y => (ouSectionBound hh.bounded t y).meas.aestronglyMeasurable)
    (weightIntegrable (ouSectionBound hh.bounded t x) μ)
    (hi.aestronglyMeasurable.const_smul a) ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun z y _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hh.deriv _) (norm_nonneg _)
  · refine Eventually.of_forall fun z y _ => ?_
    have hu : HasFDerivAt (fun w => ouPoint t w z) (a • ContinuousLinearMap.id ℝ E) y :=
      ((hasFDerivAt_id y).const_smul a).add_const _
    have hf := ((hh.smooth.differentiable one_ne_zero) (ouPoint t y z)).hasFDerivAt
    simpa only [ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id] using! hf.comp y hu

theorem timeOUGradient (hh : PositiveC1 h B c D) (t : ℝ) (x : E) :
    gradient (timeOU t h) x =
      Real.exp (-t) • (∫ z, gradient h (ouPoint t x z) ∂stdGaussian E) := by
  let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  change L (fderiv ℝ (timeOU t h) x) = Real.exp (-t) •
    ∫ z, L (fderiv ℝ h (ouPoint t x z)) ∂stdGaussian E
  rw [ouDerivCommute hh,map_smul,L.integral_comp_comm (ouDerivIntegrable hh t x)]

end
end TrimmedKeyl487
