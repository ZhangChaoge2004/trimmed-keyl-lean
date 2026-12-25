import Papers.TrimmedKeyl487.BetaLogMGF
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace TrimmedKeyl487
noncomputable section
variable {a b t u : ℝ}

def gammaSlope (a : ℝ) := deriv Real.Gamma a / Real.Gamma a

theorem gammaDifferentiable (ha : 0 < a) : DifferentiableAt ℝ Real.Gamma a := by
  refine Real.differentiableAt_Gamma fun m => ?_
  have : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  linarith

theorem gammaNotPole (ha : 0 < a) (m : ℕ) : (a:ℂ) ≠ -(m:ℂ) := by
  intro he
  have h := congrArg Complex.re he
  simp only [Complex.ofReal_re,Complex.neg_re,Complex.natCast_re] at h
  have : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  linarith

theorem gammaSlopeDigamma (ha : 0 < a) : (gammaSlope a:ℂ) = Complex.digamma (a:ℂ) := by
  have h₁ := (gammaDifferentiable ha).hasDerivAt.ofReal_comp
  have h₂ := (Complex.differentiableAt_Gamma _ (gammaNotPole ha)).hasDerivAt.comp_ofReal
  simp only [Complex.Gamma_ofReal] at h₂
  rw [gammaSlope,Complex.ofReal_div,Complex.digamma_def,logDeriv_apply,
    Complex.Gamma_ofReal,h₁.unique h₂]

theorem gammaSlopePlus (ha : 0 < a) :
    HasDerivAt (fun z => Real.Gamma (a+z)/Real.Gamma a) (gammaSlope a) (0:ℝ) := by
  have h : HasDerivAt Real.Gamma (deriv Real.Gamma a) (a+(0:ℝ)) := by
    rw [add_zero]
    exact (gammaDifferentiable ha).hasDerivAt
  simpa only [Function.comp_def,mul_one,gammaSlope] using
    (h.comp (0:ℝ) ((hasDerivAt_id' _).const_add a)).div_const (Real.Gamma a)

theorem gammaSlopeMinus (ha : 0 < a) :
    HasDerivAt (fun z => Real.Gamma (a-z)/Real.Gamma a) (-gammaSlope a) (0:ℝ) := by
  have h : HasDerivAt (fun z => Real.Gamma (a+z)/Real.Gamma a) (gammaSlope a) (-(0:ℝ)) := by
    rw [neg_zero]
    exact gammaSlopePlus ha
  simpa only [Function.comp_def,mul_neg,mul_one,sub_eq_add_neg] using
    h.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg

end
end TrimmedKeyl487
