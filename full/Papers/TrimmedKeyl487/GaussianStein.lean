import Papers.TrimmedKeyl487.SteinTest

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {g : E → ℝ} {B D : ℝ}

theorem gaussianSteinDual (hg : SteinTest g B D) :
    (∫ z, g z • InnerProductSpace.toDual ℝ E z ∂stdGaussian E) =
      ∫ z, fderiv ℝ g z ∂stdGaussian E := by
  have hi := translatedDiff hg
  rw [steinNormalized hg] at hi
  exact (normalizedLaplaceZeroDiff (steinGrowth hg)).unique hi

theorem gaussianStein (hg : SteinTest g B D) (u : E) :
    (∫ z, g z * ⟪z,u⟫ ∂stdGaussian E) = ∫ z, fderiv ℝ g z u ∂stdGaussian E := by
  have hi : Integrable (fun z => g z • InnerProductSpace.toDual ℝ E z) (stdGaussian E) := by
    have he : laplaceKernel g 0 = fun z => g z • InnerProductSpace.toDual ℝ E z := by
      funext z
      simp [laplaceKernel]
    rw [← he]
    exact laplaceKernelIntegrable (steinGrowth hg) 0
  have he := congrArg (fun L : E →L[ℝ] ℝ => L u) (gaussianSteinDual hg)
  rw [ContinuousLinearMap.integral_apply hi,
    ContinuousLinearMap.integral_apply (steinDerivativeIntegrable hg)] at he
  exact he

end
end TrimmedKeyl487
