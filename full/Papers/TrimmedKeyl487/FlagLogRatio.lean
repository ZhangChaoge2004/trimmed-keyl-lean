import Papers.TrimmedKeyl487.FlagRatio
import Papers.TrimmedKeyl487.BetaHarmonic

open MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem flagLogRatio (n : ℕ) (hs : 0 < s) (hp : isPlane s P) :
    llr (planeFlagLaw n s P) (planeFlagLaw n s (1-P))
      =ᵐ[planeFlagLaw n s P] fun U => (n:ℝ) * logOdds (flagShare P U) := by
  apply (flagToHaar n s P).ae_eq
  filter_upwards [flagRatio n hs hp] with U he
  rw [llr,he,Real.log_pow,logOdds]

end
end TrimmedKeyl487
