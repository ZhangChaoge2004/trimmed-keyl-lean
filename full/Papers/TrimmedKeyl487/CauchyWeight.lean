import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff
namespace TrimmedKeyl487
noncomputable section

def cauchyWeight (x : ℝ) := cauchyPDFReal 0 1 x / gaussianPDFReal 0 1 x

theorem cauchyWeightPos (x : ℝ) : 0 < cauchyWeight x :=
  div_pos (cauchyPDF_pos _ one_ne_zero _) (gaussianPDFReal_pos _ _ _ one_ne_zero)

theorem cauchyWeightSmooth : ContDiff ℝ ∞ cauchyWeight := by
  apply ContDiff.div _ _ (fun x => (gaussianPDFReal_pos 0 1 x one_ne_zero).ne')
  · change ContDiff ℝ ∞ (fun x => cauchyPDFReal 0 1 x)
    simp only [cauchyPDFReal,NNReal.coe_one,sub_zero,one_pow,mul_one]
    fun_prop (disch := intro x; positivity)
  · rw [gaussianPDFReal_def]
    fun_prop

theorem cauchyWeighted :
    (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (cauchyWeight x)) =
    cauchyMeasure 0 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,cauchyMeasure_of_scale_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _)
      cauchyWeightSmooth.continuous.measurable.ennreal_ofReal]
  congr 1
  funext x
  change ENNReal.ofReal (gaussianPDFReal 0 1 x) * ENNReal.ofReal (cauchyWeight x) =
    ENNReal.ofReal (cauchyPDFReal 0 1 x)
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),cauchyWeight,
    mul_div_cancel₀ _ (gaussianPDFReal_pos _ _ _ one_ne_zero).ne']

end
end TrimmedKeyl487
