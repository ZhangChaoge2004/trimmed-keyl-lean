import Papers.TrimmedKeyl487.LaplaceDiff
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ContDiff
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {g : E → ℝ} {B A : ℝ}

theorem weightedLaplaceSmooth (hg : GrowthBound g B A) : ContDiff ℝ ∞ (weightedLaplace g) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing g B A with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (show Differentiable ℝ (weightedLaplace g) from
      fun v => (laplaceDiff hg v).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨fun v => (laplaceDiff hg v).differentiableAt,by simp,fun u => ?_⟩
    simp_rw [laplaceDiffApply hg]
    exact ih (growthDirectional hg u)

def normalizedLaplace (g : E → ℝ) (v : E) :=
  Real.exp (-(‖v‖^2/2)) * weightedLaplace g v

theorem normalizedLaplaceSmooth (hg : GrowthBound g B A) : ContDiff ℝ ∞ (normalizedLaplace g) :=
  ContDiff.mul (by
    have hq : ContDiff ℝ ∞ (fun x : E => ‖x‖^2) := contDiff_id.norm_sq ℝ
    exact (hq.div_const (2:ℝ)).neg.exp) (weightedLaplaceSmooth hg)

theorem normalizedLaplaceZeroDiff (hg : GrowthBound g B A) :
    HasFDerivAt (normalizedLaplace g)
      (∫ z, g z • InnerProductSpace.toDual ℝ E z ∂stdGaussian E) 0 := by
  have h0 : HasFDerivAt (fun v : E => Real.exp (-(‖v‖^2/2))) (0 : E →L[ℝ] ℝ) 0 := by
    simpa [div_eq_mul_inv] using (((hasStrictFDerivAt_norm_sq (0:E)).hasFDerivAt.mul_const (2:ℝ)⁻¹).neg.exp)
  simpa [laplaceKernel] using! h0.mul (laplaceDiff hg 0)

end
end TrimmedKeyl487
