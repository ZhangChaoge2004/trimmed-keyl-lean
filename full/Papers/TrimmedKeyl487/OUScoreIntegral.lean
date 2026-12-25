import Papers.TrimmedKeyl487.OUFloorBound
import Papers.TrimmedKeyl487.OUScoreLimit

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c s t κ : ℝ}

theorem offsetPointIntegrable (hh : BoundedWeight h B) (ht : 0 < t) (n : ℕ) :
    Integrable (fisherPoint (shiftDensity (ouOffset n) (timeOU t h))) (stdGaussian E) := by
  rw [← timeOUShift hh]
  exact weightIntegrable (fisherBound (regularPositiveC1 hh ht (ouOffsetPositive n))) _

theorem offsetPointBound (hh : BoundedWeight h B)
    (hm : (∫ x, h x ∂stdGaussian E) = 1) (ht : 0 < t) (n : ℕ) :
    (∫ x, fisherPoint (shiftDensity (ouOffset n) (timeOU t h)) x ∂stdGaussian E) ≤
      (max B 1)^2 / t := by
  rw [← timeOUShift hh]
  exact shiftFisherBound hh hm ht (ouOffsetPositive n)

theorem offsetFisherIncreasing (hh : BoundedWeight h B) (ht : 0 < t) :
    Monotone (fun n => fisher (timeOU t (shiftDensity (ouOffset n) h))) := by
  simp_rw [timeOUShift hh]
  intro i j hij
  exact integral_mono (offsetPointIntegrable hh ht i) (offsetPointIntegrable hh ht j)
    (fun x => fisherPointIncreasing (timeOUBounded hh t) x hij)

end
end TrimmedKeyl487
