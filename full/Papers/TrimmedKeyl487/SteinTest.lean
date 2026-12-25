import Papers.TrimmedKeyl487.OUSmooth
import Mathlib.Analysis.Calculus.Gradient.Basic

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {g : E → ℝ} {B D : ℝ}

structure SteinTest (g : E → ℝ) (B D : ℝ) : Prop where
  smooth : ContDiff ℝ 1 g
  bound : ∀ x, ‖g x‖ ≤ B
  deriv : ∀ x, ‖fderiv ℝ g x‖ ≤ D

omit [FiniteDimensional ℝ E] in
theorem steinGrowth (hg : SteinTest g B D) : GrowthBound g B 0 := by
  refine ⟨hg.smooth.continuous.measurable,(norm_nonneg (g 0)).trans (hg.bound _),fun z => ?_⟩
  simpa using hg.bound z

theorem steinDerivativeIntegrable (hg : SteinTest g B D) :
    Integrable (fderiv ℝ g) (stdGaussian E) :=
  Integrable.of_bound (hg.smooth.continuous_fderiv one_ne_zero).aestronglyMeasurable D
    (Eventually.of_forall hg.deriv)

theorem translatedDiff (hg : SteinTest g B D) :
    HasFDerivAt (fun v => ∫ z, g (z+v) ∂stdGaussian E)
      (∫ z, fderiv ℝ g z ∂stdGaussian E) 0 := by
  have h0 : (fun z : E => fderiv ℝ g (z+0)) = fderiv ℝ g := by simp
  have hi : Integrable (fun z => g (z+0)) (stdGaussian E) := by
    simpa using growthIntegrable (steinGrowth hg)
  have hj : AEStronglyMeasurable (fun z => fderiv ℝ g (z+0)) (stdGaussian E) := by
    rw [h0]
    exact (steinDerivativeIntegrable hg).aestronglyMeasurable
  have hs : HasFDerivAt (fun v => ∫ z, g (z+v) ∂stdGaussian E)
      (∫ z, fderiv ℝ g (z+0) ∂stdGaussian E) 0 := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun v z => g (z+v)) (F' := fun v z => fderiv ℝ g (z+v))
      (s:= Set.univ) (bound := fun _ => D) univ_mem
      (Eventually.of_forall fun v =>
        (hg.smooth.continuous.comp (continuous_id.add_const v)).aestronglyMeasurable)
      hi hj (Eventually.of_forall fun _ _ _ => hg.deriv _) (integrable_const _) ?_
    refine Eventually.of_forall fun z v _ => ?_
    have hf := ((hg.smooth.differentiable one_ne_zero) (z+v)).hasFDerivAt
    simpa only [ContinuousLinearMap.comp_id] using!
      hf.comp v ((hasFDerivAt_id v).const_add z)
  simpa using hs

theorem steinNormalized (hg : SteinTest g B D) :
    (fun v => ∫ z, g (z+v) ∂stdGaussian E) = normalizedLaplace g := by
  funext v
  rw [gaussianTranslateTest v hg.smooth.continuous.measurable,
    normalizedLaplace,weightedLaplace,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [gaussianShiftWeight,sub_eq_add_neg,Real.exp_add]
  ring

end
end TrimmedKeyl487
