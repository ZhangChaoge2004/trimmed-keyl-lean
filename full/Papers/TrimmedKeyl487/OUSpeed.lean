import Papers.TrimmedKeyl487.OUVelocity

open MeasureTheory ProbabilityTheory Filter
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c D s t : ℝ}

def ouSpeed (h : E → ℝ) (t : ℝ) (x z : E) :=
  fderiv ℝ h (ouPoint t x z) (ouVelocity t x z)

def timeSlope (h : E → ℝ) (t : ℝ) (x : E) := ∫ z, ouSpeed h t x z ∂stdGaussian E

def speedMajorant (t D : ℝ) (x z : E) := D * ((‖ouRatio t‖+1)*(‖x‖+‖z‖))

def slopeMajorant (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] (t D : ℝ) (x : E) :=
  D * ((‖ouRatio t‖+1)*(‖x‖ + ∫ z, ‖z‖ ∂stdGaussian E))

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ouSpeedContinuous (hh : PositiveC1 h B c D) (t : ℝ) :
    Continuous (fun p : E × E => ouSpeed h t p.1 p.2) := by
  have hd := hh.smooth.continuous_fderiv one_ne_zero
  exact (hd.comp (show Continuous (fun p : E × E => ouPoint t p.1 p.2) by
    unfold ouPoint; fun_prop)).clm_apply (by unfold ouVelocity ouCross; fun_prop)

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ouSpeedEstimate (hh : PositiveC1 h B c D) (hs : s ∈ ouWindow t) (x z : E) :
    ‖ouSpeed h s x z‖ ≤ speedMajorant t D x z := by
  have hd := (norm_nonneg (fderiv ℝ h x)).trans (hh.deriv x)
  exact ((fderiv ℝ h (ouPoint s x z)).le_opNorm _).trans
    (mul_le_mul (hh.deriv _) (ouVelocityBound hs x z) (norm_nonneg _) hd)

theorem speedMajorantIntegrable (t D : ℝ) (x : E) :
    Integrable (speedMajorant t D x) (stdGaussian E) := by
  have hi : Integrable (fun z => ‖z‖) (stdGaussian E) := IsGaussian.integrable_id.norm
  exact (((integrable_const ‖x‖).add hi).const_mul (‖ouRatio t‖+1)).const_mul D

theorem speedMajorantIntegral (t D : ℝ) (x : E) :
    (∫ z, speedMajorant t D x z ∂stdGaussian E) = slopeMajorant E t D x := by
  have hi : Integrable (fun z => ‖z‖) (stdGaussian E) := IsGaussian.integrable_id.norm
  unfold speedMajorant slopeMajorant
  rw [integral_const_mul,integral_const_mul,integral_add (integrable_const _) hi,
    integral_const,probReal_univ,one_smul]

theorem slopeMajorantIntegrable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (t D : ℝ) :
    Integrable (slopeMajorant E t D) (stdGaussian E) := by
  have hi : Integrable (fun z => ‖z‖) (stdGaussian E) := IsGaussian.integrable_id.norm
  exact ((hi.add (integrable_const _)).const_mul (‖ouRatio t‖+1)).const_mul D

theorem timeSlopeMeas (hh : PositiveC1 h B c D) (t : ℝ) :
    Measurable (timeSlope h t) :=
  (ouSpeedContinuous hh t).stronglyMeasurable.integral_prod_right'.measurable

end
end TrimmedKeyl487
