import Papers.TrimmedKeyl487.FlagLogRatio
import Mathlib.InformationTheory.KullbackLeibler.Basic

open InformationTheory MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem flagLogIntegrable (n : ℕ) (hs : 0 < s) (hp : isPlane s P) :
    Integrable (llr (planeFlagLaw n s P) (planeFlagLaw n s (1-P))) (planeFlagLaw n s P) := by
  have ha : 0 < (s:ℝ) := by exact_mod_cast hs
  have hi := betaLogIntegrable (show 0 < (s:ℝ)+n by positivity) ha
  rw [← plusShareLaw n hs hp,integrable_map_measure logOddsMeas.aestronglyMeasurable
    (shareContinuous P).measurable.aemeasurable] at hi
  exact (hi.const_mul (n:ℝ)).congr (flagLogRatio n hs hp).symm

theorem flagLogMean (n : ℕ) (hs : 0 < s) (hp : isPlane s P) :
    (∫ U, llr (planeFlagLaw n s P) (planeFlagLaw n s (1-P)) U ∂planeFlagLaw n s P) =
      (n:ℝ) * ∫ x, logOdds x ∂betaMeasure ((s:ℝ)+n) s := by
  rw [integral_congr_ae (flagLogRatio n hs hp),integral_const_mul,← plusShareLaw n hs hp,
    integral_map (shareContinuous P).measurable.aemeasurable logOddsMeas.aestronglyMeasurable]

end
end TrimmedKeyl487
