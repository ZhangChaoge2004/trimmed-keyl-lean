import Papers.TrimmedKeyl487.CosineTail
import Papers.TrimmedKeyl487.OscillatingWeight

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace TrimmedKeyl487
noncomputable section

theorem oscillatingPDF (m y : ℝ) :
    gaussianPDFReal m (1/2) y = (Real.sqrt Real.pi)⁻¹ * Real.exp (-((y-m)^2)) := by
  rw [gaussianPDFReal_def]
  push_cast
  rw [show (2:ℝ)*Real.pi*(1/2) = Real.pi by ring,show (2:ℝ)*(1/2) = 1 by norm_num,div_one]

theorem oscillatingProduct {y : ℝ} (hy : 0 ≤ y) (m : ℝ) :
    (Real.sqrt Real.pi * oscillatingMass) *
        ‖gaussianPDFReal m (1/2) y * gradient oscillatingDensity y‖ =
      Real.exp (2*m*y-m^2) * cosineTail y := by
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  have hZ := zero_lt_one.trans_le oscillatingMassBounds.1
  rw [oscillatingPDF,oscillatingGradient,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by positivity : 0 < (Real.sqrt Real.pi)⁻¹ * Real.exp (-((y-m)^2))),
    abs_div,abs_of_pos hZ,abs_mul,abs_of_nonneg (by positivity :
      (0:ℝ) ≤ 2*y*Real.exp (y^2))]
  rw [show 2*m*y-m^2 = -((y-m)^2)+y^2 by ring,Real.exp_add,cosineTail]
  field_simp

theorem oscillatingNoMean {m : ℝ} (hm : 0 ≤ m) :
    ¬ Integrable (gradient oscillatingDensity) (gaussianReal m (1/2)) := by
  intro h
  have hv : (1/2:ℝ≥0) ≠ 0 := by norm_num
  rw [gaussianReal_of_var_ne_zero _ hv] at h
  have hi := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp h
  let C := Real.exp (m^2) * (Real.sqrt Real.pi * oscillatingMass)
  apply cosineTailDiverges
  refine ((hi.norm.const_mul C).integrableOn).mono' ?_ ?_
  · exact (show Continuous cosineTail by unfold cosineTail; fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy0 : 0 ≤ (y:ℝ) := le_of_lt hy
  have ht : 0 ≤ cosineTail y := by unfold cosineTail; positivity
  change ‖cosineTail y‖ ≤ C * ‖(gaussianPDF m (1/2) y).toReal • gradient oscillatingDensity y‖
  rw [Real.norm_eq_abs,abs_of_nonneg ht,gaussianPDF_def,
    ENNReal.toReal_ofReal (gaussianPDFReal_pos _ _ _ hv).le,smul_eq_mul]
  unfold C
  rw [mul_assoc,oscillatingProduct hy0,← mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_left ht (Real.one_le_exp_iff.mpr (by nlinarith [mul_nonneg hm hy0]))

end
end TrimmedKeyl487
