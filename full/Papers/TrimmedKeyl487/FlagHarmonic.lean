import Papers.TrimmedKeyl487.FlagDivergence

open InformationTheory MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem flagDigamma (hn : 0 < n) (hs : 0 < s) (hp : isPlane s P) :
    klDiv (planeFlagLaw n s P) (planeFlagLaw n s (1-P)) =
      ENNReal.ofReal ((n:ℝ) * (gammaSlope ((s:ℝ)+n) - gammaSlope s)) := by
  have ha : 0 < (s:ℝ) := by exact_mod_cast hs
  rw [flagDivergence hn hs hp,betaLogMean (by positivity) ha]

theorem flagHarmonic (hn : 0 < n) (hs : 0 < s) (hp : isPlane s P) :
    klDiv (planeFlagLaw n s P) (planeFlagLaw n s (1-P)) =
      ENNReal.ofReal ((n:ℝ) * ∑ j ∈ Finset.range n, ((s:ℝ)+j)⁻¹) := by
  rw [flagDivergence hn hs hp,betaHarmonic (by exact_mod_cast hs)]

theorem flagHarmonicReal (hn : 0 < n) (hs : 0 < s) (hp : isPlane s P) :
    (klDiv (planeFlagLaw n s P) (planeFlagLaw n s (1-P))).toReal =
      (n:ℝ) * ∑ j ∈ Finset.range n, ((s:ℝ)+j)⁻¹ := by
  rw [flagHarmonic hn hs hp,ENNReal.toReal_ofReal (by positivity)]

end
end TrimmedKeyl487
