import Papers.TrimmedKeyl487.BetaLogMean

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace TrimmedKeyl487
noncomputable section
variable {a b t u : ℝ}

theorem betaHarmonic (ha : 0 < a) (n : ℕ) :
    (∫ x, logOdds x ∂betaMeasure (a+n) a) =
      ∑ j ∈ Finset.range n, (a+(j:ℝ))⁻¹ := by
  have h : 0 < a+n := by positivity
  rw [betaLogMean h ha,← Complex.ofReal_inj,Complex.ofReal_sub,gammaSlopeDigamma h,
    gammaSlopeDigamma ha,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.digamma_apply_add_nat (gammaNotPole ha),add_sub_cancel_left]
  simp only [Complex.ofReal_sum,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast]

theorem betaHarmonicBound (ha : 0 < a) (n : ℕ) :
    (n:ℝ) * (∫ x, logOdds x ∂betaMeasure (a+n) a) ≤ (n:ℝ)^2/a := by
  rw [betaHarmonic ha n]
  calc
    _ ≤ (n:ℝ) * ∑ _j ∈ Finset.range n, a⁻¹ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
      exact le_of_eq_of_le (one_div _).symm ((one_div_le_one_div_of_le ha
        (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans_eq (one_div _))
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

end
end TrimmedKeyl487
