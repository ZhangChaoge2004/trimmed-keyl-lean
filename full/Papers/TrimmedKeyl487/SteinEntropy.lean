import Papers.TrimmedKeyl487.SteinSection
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c D : ℝ}

def entropySlope (h : E → ℝ) (x : E) := 1 + Real.log (h x)

def slopeBound (B c : ℝ) := 1 + |Real.log c| + |Real.log B|

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem entropySlopeDiff (hh : PositiveC1 h B c D) (x : E) :
    fderiv ℝ (entropySlope h) x = (h x)⁻¹ • fderiv ℝ h x :=
  ((((hh.smooth.differentiable one_ne_zero) x).hasFDerivAt.log
    (hh.pos.trans_le (hh.floor x)).ne').const_add (1:ℝ)).fderiv

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem entropySteinTest (hh : PositiveC1 h B c D) :
    SteinTest (entropySlope h) (slopeBound B c) (c⁻¹*D) := by
  refine ⟨contDiff_const.add (hh.smooth.log (fun x => (hh.pos.trans_le (hh.floor x)).ne')),
    fun x => ?_,fun x => ?_⟩
  · have hp := hh.pos.trans_le (hh.floor x)
    have hl := Real.log_le_log hh.pos (hh.floor x)
    have hu := Real.log_le_log hp (hh.bounded.hi x)
    rw [entropySlope,Real.norm_eq_abs,abs_le,slopeBound]
    constructor <;> linarith [le_abs_self (Real.log B),neg_le_abs (Real.log c),
      abs_nonneg (Real.log B),abs_nonneg (Real.log c)]
  · rw [entropySlopeDiff hh,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hh.pos.trans_le (hh.floor x)))]
    exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le hh.pos (hh.floor x)) (hh.deriv _) (norm_nonneg _) (inv_nonneg.mpr hh.pos.le)

omit [BorelSpace E] in
theorem entropySlopePair (hh : PositiveC1 h B c D) (x : E) :
    fderiv ℝ (entropySlope h) x (gradient h x) = fisherPoint h x := by
  rw [entropySlopeDiff hh]
  change (h x)⁻¹ * fderiv ℝ h x (gradient h x) = _
  rw [← inner_gradient_left,real_inner_self_eq_norm_sq,gradient,
    (InnerProductSpace.toDual ℝ E).symm.norm_map,fisherPoint,div_eq_inv_mul]

end
end TrimmedKeyl487
