import Papers.TrimmedKeyl487.LaplaceSmooth
import Papers.TrimmedKeyl487.OUTranslate

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B t : ℝ}

def ouSection (h : E → ℝ) (t : ℝ) (x z : E) :=
  h (Real.exp (-t) • x + Real.sqrt (1-Real.exp (-2*t)) • z)

theorem ouSectionBound (hh : BoundedWeight h B) (t : ℝ) (x : E) :
    BoundedWeight (ouSection h t x) B :=
  weightComp hh (measurable_const.add (measurable_id.const_smul _))

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem boundedGrowth (hh : BoundedWeight h B) : GrowthBound h B 0 := by
  refine ⟨hh.meas,(hh.lo 0).trans (hh.hi 0),fun z => ?_⟩
  simpa [Real.norm_eq_abs,abs_of_nonneg (hh.lo z)] using hh.hi z

theorem timeOUFactor (hh : Measurable h) (ht : 0 < t) (x : E) :
    timeOU t h = (normalizedLaplace (ouSection h t x)) ∘ (fun y => ouRatio t • (y-x)) := by
  funext y
  have he := timeOUTranslate hh ht x (y-x)
  rw [add_comm x,sub_add_cancel] at he
  rw [he,Function.comp_apply,normalizedLaplace,weightedLaplace,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [gaussianShiftWeight,sub_eq_add_neg,Real.exp_add,ouSection]
  ring

theorem timeOUSmooth (hh : BoundedWeight h B) (ht : 0 < t) :
    ContDiff ℝ ∞ (timeOU t h) := by
  rw [timeOUFactor hh.meas ht 0]
  exact (normalizedLaplaceSmooth (boundedGrowth (ouSectionBound hh t 0))).comp (by fun_prop)

theorem timeOUDiff (hh : BoundedWeight h B) (ht : 0 < t) (x : E) :
    HasFDerivAt (timeOU t h)
      (ouRatio t • (∫ z, ouSection h t x z • InnerProductSpace.toDual ℝ E z ∂stdGaussian E)) x := by
  have hg := boundedGrowth (ouSectionBound hh t x)
  have hu : HasFDerivAt (fun y => ouRatio t • (y-x)) (ouRatio t • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id x).sub_const x).const_smul _
  have hd := normalizedLaplaceZeroDiff hg
  have hz : ouRatio t • (x-x) = 0 := by simp
  conv at hd => rhs; rw [← hz]
  rw [timeOUFactor hh.meas ht x]
  simpa only [ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id] using hd.comp x hu

theorem timeOUDiffBound (hh : BoundedWeight h B) (ht : 0 < t) (x : E) :
    ‖fderiv ℝ (timeOU t h) x‖ ≤ ‖ouRatio t‖ * (B * ∫ z, ‖z‖ ∂stdGaussian E) := by
  rw [(timeOUDiff hh ht x).fderiv,norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (norm_nonneg _)
  have hu := ouSectionBound hh t x
  have hi : Integrable (fun z => ‖z‖) (stdGaussian E) := IsGaussian.integrable_id.norm
  have hk : Integrable (fun z => ouSection h t x z • InnerProductSpace.toDual ℝ E z)
      (stdGaussian E) := by
    have he : laplaceKernel (ouSection h t x) 0 =
        fun z => ouSection h t x z • InnerProductSpace.toDual ℝ E z := by
      funext z
      simp [laplaceKernel]
    rw [← he]
    exact laplaceKernelIntegrable (boundedGrowth hu) 0
  rw [← integral_const_mul]
  refine integral_mono hk.norm (hi.const_mul B) (fun z => ?_)
  simp only [norm_smul,(InnerProductSpace.toDual ℝ E).norm_map,Real.norm_eq_abs,
    abs_of_nonneg (hu.lo z)]
  exact mul_le_mul_of_nonneg_right (hu.hi z) (norm_nonneg z)

theorem regularSmooth (hh : BoundedWeight h B) {s κ : ℝ} (hs : 0 < s) (hk : 0 < κ) :
    ContDiff ℝ ∞ (ouRegular h (s,κ)) ∧
    ∀ x, ‖fderiv ℝ (ouRegular h (s,κ)) x‖ ≤
      ‖ouRatio s‖ * (max B 1 * ∫ z, ‖z‖ ∂stdGaussian E) :=
  ⟨timeOUSmooth (shiftDensityBounds hh hk.le).1 hs,
    timeOUDiffBound (shiftDensityBounds hh hk.le).1 hs⟩

end
end TrimmedKeyl487
