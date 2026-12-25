import Papers.TrimmedKeyl487.OscillatingTail

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace TrimmedKeyl487
noncomputable section

def oscillationTime : ℝ := Real.log 2 / 2

theorem oscillationTimePos : 0 < oscillationTime :=
  half_pos (Real.log_pos (by norm_num : (1:ℝ) < 2))

theorem oscillationNoiseSq :
    Real.sqrt (1 - Real.exp (-2*oscillationTime)) ^ 2 = 1/2 := by
  rw [show -2*oscillationTime = -Real.log 2 by unfold oscillationTime; ring,
    Real.exp_neg,Real.exp_log (by norm_num)]
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

theorem oscillationLaw (x : ℝ) :
    (gaussianReal 0 1).map (fun z => Real.exp (-oscillationTime)*x +
        Real.sqrt (1-Real.exp (-2*oscillationTime))*z) =
      gaussianReal (Real.exp (-oscillationTime)*x) (1/2) := by
  let a := Real.exp (-oscillationTime)
  let b := Real.sqrt (1-Real.exp (-2*oscillationTime))
  have h : NNReal.mk (b^2) (sq_nonneg b) = 1/2 := by
    ext
    push_cast
    exact oscillationNoiseSq
  change (gaussianReal 0 1).map ((fun y => a*x+y) ∘ (fun z => b*z)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,h,mul_one,
    mul_zero,gaussianReal_map_const_add,zero_add]

theorem oscillationNoiseNoMean {x : ℝ} (hx : 0 ≤ x) :
    ¬ Integrable (fun z => gradient oscillatingDensity (Real.exp (-oscillationTime)*x +
      Real.sqrt (1-Real.exp (-2*oscillationTime))*z)) (gaussianReal 0 1) := by
  have hg : Continuous (gradient oscillatingDensity) := by
    simp_rw [show gradient oscillatingDensity = _ from funext oscillatingGradient]
    fun_prop
  have h := oscillatingNoMean (mul_nonneg (Real.exp_pos (-oscillationTime)).le hx)
  rw [← oscillationLaw,integrable_map_measure hg.aestronglyMeasurable (by fun_prop)] at h
  exact h

end
end TrimmedKeyl487
