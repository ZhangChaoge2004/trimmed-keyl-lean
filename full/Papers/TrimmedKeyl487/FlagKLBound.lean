import Papers.TrimmedKeyl487.FlagHarmonic

open InformationTheory MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem flagKLBound (hn : 0 < n) (hs : 0 < s) (hp : isPlane s P) :
    klDiv (planeFlagLaw n s P) (planeFlagLaw n s (1-P)) ≤
      ENNReal.ofReal ((n:ℝ)^2/s) := by
  rw [flagDivergence hn hs hp]
  exact ENNReal.ofReal_le_ofReal (betaHarmonicBound (by exact_mod_cast hs) n)

theorem flagKLDimension (hn : 0 < n) (hs : 0 < s) (hp : isPlane s P) :
    klDiv (planeFlagLaw n s P) (planeFlagLaw n s (1-P)) ≤
      ENNReal.ofReal (2*(n:ℝ)^2/((2*s:ℕ):ℝ)) := by
  have he : 2*(n:ℝ)^2/((2*s:ℕ):ℝ) = (n:ℝ)^2/s := by
    push_cast
    exact mul_div_mul_left _ _ (by norm_num)
  rw [he]
  exact flagKLBound hn hs hp

end
end TrimmedKeyl487
