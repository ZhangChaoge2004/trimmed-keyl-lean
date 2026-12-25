import Papers.TrimmedKeyl487.GammaLogSlope

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace TrimmedKeyl487
noncomputable section
variable {a b t u : ℝ}

theorem betaLogMean (ha : 0 < a) (hb : 0 < b) :
    (∫ x, logOdds x ∂betaMeasure a b) = gammaSlope a - gammaSlope b := by
  rw [← deriv_mgf_zero (betaExpInterior ha hb),(betaLogMGF ha hb).deriv_eq]
  refine ((gammaSlopePlus ha).mul (gammaSlopeMinus hb)).deriv.trans ?_
  simp only [neg_zero,add_zero,div_self (Real.Gamma_pos_of_pos ha).ne',
    div_self (Real.Gamma_pos_of_pos hb).ne',mul_one,one_mul,sub_eq_add_neg]

end
end TrimmedKeyl487
