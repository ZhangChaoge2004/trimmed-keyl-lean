import Papers.TrimmedKeyl487.FlagLogMean

open InformationTheory MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem flagDivergence (hn : 0 < n) (hs : 0 < s) (hp : isPlane s P) :
    klDiv (planeFlagLaw n s P) (planeFlagLaw n s (1-P)) =
      ENNReal.ofReal ((n:ℝ) * ∫ x, logOdds x ∂betaMeasure ((s:ℝ)+n) s) := by
  have : NeZero s := ⟨hs.ne'⟩
  have := planeFlagProbability hn hp
  have := planeFlagProbability hn (balancedComplement hp rfl)
  rw [klDiv_of_ac_of_integrable (flagContinuity n hs hp) (flagLogIntegrable n hs hp),
    flagLogMean n hs hp,probReal_univ,probReal_univ,add_sub_cancel_right]

theorem flagDivergenceFinite (n : ℕ) (hs : 0 < s) (hp : isPlane s P) :
    klDiv (planeFlagLaw n s P) (planeFlagLaw n s (1-P)) ≠ ∞ :=
  klDiv_ne_top (flagContinuity n hs hp) (flagLogIntegrable n hs hp)

end
end TrimmedKeyl487
