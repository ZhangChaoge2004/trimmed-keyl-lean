import Papers.TrimmedKeyl487.OUSpeed

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c D s t : ℝ}

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ouSectionTimeDiff (hh : PositiveC1 h B c D) (ht : 0 < t) (x z : E) :
    HasDerivAt (fun s => ouSection h s x z) (ouSpeed h t x z) t :=
  ((hh.smooth.differentiable one_ne_zero) (ouPoint t x z)).hasFDerivAt.comp_hasDerivAt t
    (ouVelocityDiff ht x z)

theorem ouTimeDiff (hh : PositiveC1 h B c D) (ht : 0 < t) (x : E) :
    Integrable (ouSpeed h t x) (stdGaussian E) ∧
    HasDerivAt (fun s => timeOU s h x) (timeSlope h t x) t := by
  have he : (fun s => timeOU s h x) = fun s => ∫ z, ouSection h s x z ∂stdGaussian E :=
    funext fun s => timeOUFormula s h x
  rw [he]
  have hm : Continuous (ouSpeed h t x) :=
    (ouSpeedContinuous hh t).comp (continuous_const.prodMk continuous_id)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s => ouSection h s x)
    (F' := fun s => ouSpeed h s x) (bound := speedMajorant t D x)
    (ouWindowMem ht) (Eventually.of_forall fun s => (ouSectionBound hh.bounded s x).meas.aestronglyMeasurable)
    (weightIntegrable (ouSectionBound hh.bounded t x) _) hm.aestronglyMeasurable
    (Eventually.of_forall fun z s hs => ouSpeedEstimate hh hs x z)
    (speedMajorantIntegrable t D x) (Eventually.of_forall fun z s hs =>
      ouSectionTimeDiff hh hs.1 x z)

theorem timeSlopeBound (hh : PositiveC1 h B c D) (hs : s ∈ ouWindow t) (x : E) :
    ‖timeSlope h s x‖ ≤ slopeMajorant E t D x := by
  rw [← speedMajorantIntegral,timeSlope]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (ouTimeDiff hh hs.1 x).1.norm (speedMajorantIntegrable _ _ _)
      (ouSpeedEstimate hh hs x))

theorem timeSlopeIntegrable (hh : PositiveC1 h B c D) (ht : 0 < t) :
    Integrable (timeSlope h t) (stdGaussian E) :=
  (slopeMajorantIntegrable E t D).mono' (timeSlopeMeas hh t).aestronglyMeasurable
    (Eventually.of_forall (timeSlopeBound hh (show t ∈ ouWindow t from
      ⟨ht,lt_add_one _⟩)))

end
end TrimmedKeyl487
