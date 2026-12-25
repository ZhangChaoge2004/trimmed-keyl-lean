import Papers.TrimmedKeyl487.GaussianGrowth
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {g : E → ℝ} {B A : ℝ}

def weightedLaplace (g : E → ℝ) (v : E) := ∫ z, g z * Real.exp ⟪z,v⟫ ∂stdGaussian E

def laplaceKernel (g : E → ℝ) (v z : E) : E →L[ℝ] ℝ :=
  g z • (Real.exp ⟪z,v⟫ • InnerProductSpace.toDual ℝ E z)

theorem laplaceKernelBound (hg : GrowthBound g B A) (v z : E) {R : ℝ} (hv : ‖v‖ ≤ R) :
    ‖laplaceKernel g v z‖ ≤ B * Real.exp ((A+R+1)*‖z‖) := by
  have ht : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
  rw [laplaceKernel,norm_smul,norm_smul,← mul_assoc,← norm_mul,
    (InnerProductSpace.toDual ℝ E).norm_map,add_mul,one_mul,Real.exp_add,← mul_assoc]
  have hu := ((growthTilt hg v).bound z).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (add_le_add le_rfl hv) (norm_nonneg z)))
    hg.nonneg)
  exact mul_le_mul hu ht (norm_nonneg _) (mul_nonneg hg.nonneg (Real.exp_pos _).le)

theorem laplaceKernelMeas (hg : GrowthBound g B A) (v : E) :
    AEStronglyMeasurable (laplaceKernel g v) (stdGaussian E) := by
  have ht : Continuous (fun z => Real.exp ⟪z,v⟫ • InnerProductSpace.toDual ℝ E z) := by
    fun_prop
  exact hg.meas.aestronglyMeasurable.smul ht.aestronglyMeasurable

theorem laplaceKernelIntegrable (hg : GrowthBound g B A) (v : E) :
    Integrable (laplaceKernel g v) (stdGaussian E) :=
  ((gaussianExpNorm E (A+‖v‖+1)).const_mul B).mono' (laplaceKernelMeas hg v)
    (Eventually.of_forall fun z => laplaceKernelBound hg v z le_rfl)

theorem laplaceDiff (hg : GrowthBound g B A) (v : E) :
    HasFDerivAt (weightedLaplace g) (∫ z, laplaceKernel g v z ∂stdGaussian E) v := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y z => g z * Real.exp ⟪z,y⟫) (F' := laplaceKernel g)
    (Metric.ball_mem_nhds v zero_lt_one) (Eventually.of_forall fun y =>
      (growthTilt hg y).meas.aestronglyMeasurable) (growthIntegrable (growthTilt hg v))
    (laplaceKernelMeas hg v) ?_ ((gaussianExpNorm E (A+(‖v‖+1)+1)).const_mul B) ?_
  · refine Eventually.of_forall fun z y hy => laplaceKernelBound hg y z ?_
    have he := dist_triangle y v 0
    rw [dist_zero_right,dist_zero_right] at he
    linarith [Metric.mem_ball.mp hy]
  · exact Eventually.of_forall fun z y _ =>
      (InnerProductSpace.toDual ℝ E z).hasFDerivAt.exp.const_mul (g z)

theorem laplaceDiffApply (hg : GrowthBound g B A) (u v : E) :
    fderiv ℝ (weightedLaplace g) v u = weightedLaplace (fun z => g z * ⟪z,u⟫) v := by
  rw [(laplaceDiff hg v).fderiv,ContinuousLinearMap.integral_apply (laplaceKernelIntegrable hg v)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change g z * (Real.exp ⟪z,v⟫ * ⟪z,u⟫) = g z * ⟪z,u⟫ * Real.exp ⟪z,v⟫
  ring

end
end TrimmedKeyl487
