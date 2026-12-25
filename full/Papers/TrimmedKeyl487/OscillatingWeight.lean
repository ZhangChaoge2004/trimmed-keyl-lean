import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory
open scoped ContDiff
namespace TrimmedKeyl487
noncomputable section

def oscillatingBase (y : ℝ) := 2 + Real.sin (Real.exp (y^2))

def oscillatingMass : ℝ := ∫ y, oscillatingBase y ∂gaussianReal 0 1

def oscillatingDensity (y : ℝ) := oscillatingBase y / oscillatingMass

theorem oscillatingRange (y : ℝ) : 1 ≤ oscillatingBase y ∧ oscillatingBase y ≤ 3 := by
  unfold oscillatingBase
  constructor <;> linarith [Real.neg_one_le_sin (Real.exp (y^2)),Real.sin_le_one (Real.exp (y^2))]

theorem oscillatingSmooth : ContDiff ℝ ∞ oscillatingDensity := by
  unfold oscillatingDensity oscillatingBase
  fun_prop

theorem oscillatingIntegrable : Integrable oscillatingBase (gaussianReal 0 1) := by
  have hc : Continuous oscillatingBase := by unfold oscillatingBase; fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable 3 (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (oscillatingRange y).1)]
  exact (oscillatingRange y).2

theorem oscillatingMassBounds : 1 ≤ oscillatingMass ∧ oscillatingMass ≤ 3 := by
  constructor
  · simpa only [integral_const,probReal_univ,one_smul,oscillatingMass] using
      integral_mono (integrable_const (1:ℝ)) oscillatingIntegrable (fun y => (oscillatingRange y).1)
  · simpa only [integral_const,probReal_univ,one_smul,oscillatingMass] using
      integral_mono oscillatingIntegrable (integrable_const (3:ℝ)) (fun y => (oscillatingRange y).2)

theorem oscillatingNormalized : (∫ y, oscillatingDensity y ∂gaussianReal 0 1) = 1 := by
  unfold oscillatingDensity
  rw [integral_div]
  exact div_self (zero_lt_one.trans_le oscillatingMassBounds.1).ne'

theorem oscillatingBound (y : ℝ) : 1/3 ≤ oscillatingDensity y ∧ oscillatingDensity y ≤ 3 := by
  have hm := zero_lt_one.trans_le oscillatingMassBounds.1
  rw [oscillatingDensity,le_div_iff₀ hm,div_le_iff₀ hm]
  constructor <;> linarith [oscillatingRange y,oscillatingMassBounds]

theorem oscillatingGradient (y : ℝ) :
    gradient oscillatingDensity y =
      2*y*Real.exp (y^2)*Real.cos (Real.exp (y^2))/oscillatingMass := by
  have hd := (((hasDerivAt_id' y).pow 2).exp.sin.const_add (2:ℝ)).div_const oscillatingMass
  rw [gradient_eq_deriv']
  change deriv (fun z : ℝ => (2+Real.sin (Real.exp (z^2)))/oscillatingMass) y = _
  simp only [Pi.pow_apply] at hd
  rw [hd.deriv]
  ring

end
end TrimmedKeyl487
