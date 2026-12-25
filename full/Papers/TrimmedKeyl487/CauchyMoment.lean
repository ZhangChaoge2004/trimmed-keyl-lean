import Papers.TrimmedKeyl487.CauchyWeight
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

theorem cauchyNoMoment : ¬ Integrable (fun x => x) (cauchyMeasure 0 1) := by
  intro h
  rw [cauchyMeasure_of_scale_ne_zero _ one_ne_zero] at h
  have hi := (integrable_withDensity_iff_integrable_smul' (measurable_cauchyPDF _ _)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp h
  apply not_integrableOn_Ioi_inv (a:=1)
  refine ((hi.const_mul (2*Real.pi)).integrableOn).mono'
    measurable_inv.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change (1:ℝ) < x at hx
  have hx0 : 0 < x := by linarith
  change ‖x⁻¹‖ ≤ 2 * Real.pi * ((cauchyPDF 0 1 x).toReal • x)
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx0),cauchyPDF_def,
      ENNReal.toReal_ofReal (cauchyPDF_pos _ one_ne_zero _).le,smul_eq_mul,
      cauchyPDFReal_def,NNReal.coe_one,sub_zero,one_pow,mul_one]
  have hpi := Real.pi_pos
  field_simp
  nlinarith

end
end TrimmedKeyl487
