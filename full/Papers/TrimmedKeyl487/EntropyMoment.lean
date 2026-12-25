import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

theorem entropyDominatesLinear (x r : ℝ) (hr : 0 ≤ r) :
    ‖r*x‖ ≤ |r * Real.log r| + Real.exp (1*x) + Real.exp (-1*x) := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hr,one_mul,neg_one_mul]
  rcases hr.eq_or_lt with h | h
  · rw [← h]
    simp [add_nonneg (Real.exp_pos x).le (Real.exp_pos (-x)).le]
  have hp : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hx]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hs := Real.add_one_le_exp (|x| - Real.log r)
  rw [Real.exp_sub,Real.exp_log h,le_div_iff₀ h] at hs
  linarith [le_abs_self (r * Real.log r)]

theorem gaussianKLFirstMoment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : klDiv μ (gaussianReal 0 1) ≠ ∞) : Integrable (fun x => x) μ := by
  obtain ⟨ha,hb⟩ := klDiv_ne_top_iff.mp h
  rw [← integrable_toReal_rnDeriv_mul_iff ha]
  have hi := (integrable_rnDeriv_mul_log_iff ha).mpr hb
  have hp := integrable_exp_mul_gaussianReal (μ:=0) (v:=1) 1
  have hn := integrable_exp_mul_gaussianReal (μ:=0) (v:=1) (-1)
  refine ((hi.abs.add hp).add hn).mono' ?_ (Filter.Eventually.of_forall fun x =>
    entropyDominatesLinear x _ ENNReal.toReal_nonneg)
  exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal.mul measurable_id).aestronglyMeasurable

end
end TrimmedKeyl487
