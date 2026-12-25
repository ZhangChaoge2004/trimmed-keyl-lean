import Papers.TrimmedKeyl487.FlagContinuity

open MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem flagRatio (n : ℕ) (hs : 0 < s) (hp : isPlane s P) :
    (fun U => ((planeFlagLaw n s P).rnDeriv (planeFlagLaw n s (1-P)) U).toReal)
      =ᵐ[rotations (2*s)] fun U => (flagShare P U / (1-flagShare P U))^n := by
  filter_upwards [flagDerivative n hs hp] with U he
  rw [he,complementDensity,planeDensity,div_pow]
  exact mul_div_mul_left _ _ (balancedScalePos n hs).ne'

end
end TrimmedKeyl487
