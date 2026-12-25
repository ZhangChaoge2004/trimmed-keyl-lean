import Papers.TrimmedKeyl487.BetaTilt

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {a b t u : ℝ}

theorem betaPower (ha : 0 < a) (hb : 0 < b) (ht : 0 < a+t) (hu : 0 < b+u) :
    (∫ x, betaWeight t u x ∂betaMeasure a b) = betaRatio a b t u := by
  have := isProbabilityMeasureBeta ht hu
  have hh := integral_withDensity_eq_integral_toReal_smul
    (μ:=betaMeasure a b) (betaWeightMeas t u).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun _ => (1:ℝ))
  rw [betaTilt ha hb ht hu,integral_smul_measure,integral_const,probReal_univ,one_smul,
    ENNReal.toReal_ofReal (betaRatioPos ha hb ht hu).le,smul_eq_mul,mul_one] at hh
  refine Eq.trans ?_ hh.symm
  apply integral_congr_ae
  filter_upwards [betaInterior a b] with x hx
  rw [ENNReal.toReal_ofReal,smul_eq_mul,mul_one]
  exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)

theorem betaPowerIntegrable (ha : 0 < a) (hb : 0 < b) (ht : 0 < a+t) (hu : 0 < b+u) :
    Integrable (betaWeight t u) (betaMeasure a b) := by
  by_contra hn
  have h := betaPower ha hb ht hu
  rw [integral_undef hn] at h
  exact (betaRatioPos ha hb ht hu).ne h

end
end TrimmedKeyl487
