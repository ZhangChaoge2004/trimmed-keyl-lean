import Papers.TrimmedKeyl487.GaussianStein
import Papers.TrimmedKeyl487.RegularFisher

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {g : E → ℝ} {B D : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem steinSectionDiff (hg : SteinTest g B D) (t : ℝ) (x z : E) :
    fderiv ℝ (fun u => g (ouPoint t x u)) z =
      Real.sqrt (1-Real.exp (-2*t)) • fderiv ℝ g (ouPoint t x z) := by
  let b := Real.sqrt (1-Real.exp (-2*t))
  have hu : HasFDerivAt (ouPoint t x) (b • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id z).const_smul b).const_add _
  have hf := ((hg.smooth.differentiable one_ne_zero) (ouPoint t x z)).hasFDerivAt
  apply HasFDerivAt.fderiv
  simpa only [ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id] using! hf.comp z hu

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem steinSection (hg : SteinTest g B D) (t : ℝ) (x : E) :
    SteinTest (fun z => g (ouPoint t x z)) B (Real.sqrt (1-Real.exp (-2*t))*D) := by
  refine ⟨hg.smooth.comp (by unfold ouPoint; fun_prop),fun _ => hg.bound _,fun z => ?_⟩
  rw [steinSectionDiff hg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hg.deriv _) (Real.sqrt_nonneg _)

theorem steinPoint (hg : SteinTest g B D) (t : ℝ) (x : E) (h : E → ℝ) :
    (∫ z, g (ouPoint t x z) * fderiv ℝ h x z ∂stdGaussian E) =
      Real.sqrt (1-Real.exp (-2*t)) *
        ∫ z, fderiv ℝ g (ouPoint t x z) (gradient h x) ∂stdGaussian E := by
  have hs := gaussianStein (steinSection hg t x) (gradient h x)
  simp only [inner_gradient_right,conj_trivial,steinSectionDiff hg,
    smul_apply,smul_eq_mul,integral_const_mul] at hs
  exact hs

end
end TrimmedKeyl487
