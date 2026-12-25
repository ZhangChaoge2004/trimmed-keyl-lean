import Papers.TrimmedKeyl487.BetaRatio

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {a b t u : ℝ}

theorem betaMoment (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (∫ x, x^n ∂betaMeasure a b) = ∏ j ∈ Finset.range n, (a+j)/(a+b+j) := by
  rw [← betaRatioProd ha hb]
  simpa only [betaWeight,Real.rpow_natCast,Real.rpow_zero,mul_one] using
    betaPower ha hb (show 0 < a+n by positivity) (show 0 < b+0 by positivity)

theorem betaRatioSymm (a t : ℝ) : betaRatio a a 0 t = betaRatio a a t 0 := by
  simp only [betaRatio,beta,add_zero]
  rw [add_comm a (a+t),mul_comm (Real.Gamma a) (Real.Gamma (a+t))]

end
end TrimmedKeyl487
