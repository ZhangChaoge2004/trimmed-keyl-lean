import Papers.TrimmedKeyl487.GaussianTilt

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem gaussianTiltMGF (v w : E) :
    mgf (fun x => ⟪x+v,w⟫) (stdGaussian E) = mgf (fun x => ⟪x,w⟫) (gaussianTilt v) := by
  funext r
  rw [translatedMGF]
  change _ = ∫ x, Real.exp (r * ⟪x,w⟫) ∂gaussianTilt v
  simp_rw [← real_inner_smul_right,gaussianTiltLaplace]

theorem gaussianTiltProjection (v w : E) :
    (stdGaussian E).map (fun x => ⟪x+v,w⟫) = (gaussianTilt v).map (fun x => ⟪x,w⟫) := by
  have : IsProbabilityMeasure (gaussianTilt v) := gaussianTiltProb v
  refine Measure.ext_of_complexMGF_eq (by fun_prop) (by fun_prop) (funext fun z => ?_)
  apply eqOn_complexMGF_of_mgf (gaussianTiltMGF v w)
  simp [translatedDomain]

theorem gaussianTranslate (v : E) :
    (stdGaussian E).map (fun x => x+v) = gaussianTilt v := by
  have : IsProbabilityMeasure (gaussianTilt v) := gaussianTiltProb v
  refine Measure.ext_of_charFun (funext fun w => ?_)
  have ht : Measurable (fun x => x + v) := measurable_id.add_const v
  rw [charFun_map_eq_charFun_map_inner_one ht.aemeasurable,
    gaussianTiltProjection]
  simpa using (charFun_map_eq_charFun_map_inner_one
    (μ:=gaussianTilt v) aemeasurable_id w).symm

theorem gaussianTranslateTest (v : E) {g : E → ℝ} (hg : Measurable g) :
    (∫ x, g (x+v) ∂stdGaussian E) =
      ∫ x, gaussianShiftWeight v x * g x ∂stdGaussian E := by
  have ht : Measurable (fun x => x + v) := measurable_id.add_const v
  rw [← integral_map ht.aemeasurable hg.aestronglyMeasurable,
    gaussianTranslate,gaussianTiltEval]

end
end TrimmedKeyl487
