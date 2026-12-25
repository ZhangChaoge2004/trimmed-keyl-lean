import Papers.TrimmedKeyl487.GaussianTranslate
import Papers.TrimmedKeyl487.OUExtension

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {t : ℝ}

def ouRatio (t : ℝ) := Real.exp (-t) / Real.sqrt (1-Real.exp (-2*t))

theorem ouNoisePos (ht : 0 < t) : 0 < Real.sqrt (1-Real.exp (-2*t)) :=
  Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

theorem timeOUTranslate (hh : Measurable h) (ht : 0 < t) (x v : E) :
    timeOU t h (x+v) = ∫ z, gaussianShiftWeight (ouRatio t • v) z *
      h (Real.exp (-t) • x + Real.sqrt (1-Real.exp (-2*t)) • z) ∂stdGaussian E := by
  let a := Real.exp (-t)
  let b := Real.sqrt (1-Real.exp (-2*t))
  have hb : b ≠ 0 := (ouNoisePos ht).ne'
  have hg : Measurable (fun z => h (a • x + b • z)) :=
    hh.comp (measurable_const.add (measurable_id.const_smul _))
  rw [timeOUFormula,← gaussianTranslateTest (ouRatio t • v) hg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change h (a • (x+v) + b • z) = h (a • x + b • (z + (a/b) • v))
  rw [smul_add,smul_add,smul_smul,mul_div_cancel₀ _ hb,add_assoc,add_comm (a • v)]

end
end TrimmedKeyl487
