import Papers.TrimmedKeyl487.BetaPower

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {a b t u : ℝ}

theorem betaStep (ha : 0 < a) (hb : 0 < b) :
    beta (a+1) b = a/(a+b) * beta a b := by
  rw [beta,beta,show a+1+b=a+b+1 by ring,Real.Gamma_add_one ha.ne',
    Real.Gamma_add_one (add_pos ha hb).ne']
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem betaRatioProd (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    betaRatio a b n 0 = ∏ j ∈ Finset.range n, (a+j)/(a+b+j) := by
  simp only [betaRatio,add_zero]
  induction n with
  | zero => simp [(beta_pos ha hb).ne']
  | succ n ih =>
    rw [Finset.prod_range_succ,Nat.cast_succ,← add_assoc,betaStep (by positivity) hb,← ih,
      show a+(n:ℝ)+b = a+b+n by ring]
    ring

end
end TrimmedKeyl487
