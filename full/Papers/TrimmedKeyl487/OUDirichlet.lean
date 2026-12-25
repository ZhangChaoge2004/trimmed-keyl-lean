import Papers.TrimmedKeyl487.OUExchangeIntegral

open MeasureTheory ProbabilityTheory
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h g : E → ℝ} {B c D K M t : ℝ}

theorem ouGradientIntegrable (hh : PositiveC1 h B c D) (t : ℝ) (x : E) :
    Integrable (fun z => gradient h (ouPoint t x z)) (stdGaussian E) := by
  let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact L.integrable_comp (ouDerivIntegrable hh t x)

theorem ouEnergyApply (hh : PositiveC1 h B c D) (t : ℝ) (g : E → ℝ) (x : E) :
    Real.exp (-t) * ouEnergy t h g x = fderiv ℝ g x (gradient (timeOU t h) x) := by
  rw [timeOUGradient hh,map_smul,smul_eq_mul,ouEnergy,
    (fderiv ℝ g x).integral_comp_comm (ouGradientIntegrable hh t x)]

theorem ouDirichlet (hh : PositiveC1 h B c D) (hg : SteinTest g K M) (ht : 0 < t) :
    -ouRatio t * (∫ x, ouTransport t h g x ∂stdGaussian E) =
      -(∫ x, fderiv ℝ g x (gradient (timeOU t h) x) ∂stdGaussian E) := by
  rw [ouExchangeIntegral hh hg ht.le,← mul_assoc,neg_mul,ouRatio,div_mul_cancel₀ _ (ouNoisePos ht).ne',
    neg_mul,← integral_const_mul]
  exact congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall (ouEnergyApply hh t g)))

end
end TrimmedKeyl487
