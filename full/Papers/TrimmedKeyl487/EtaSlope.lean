import Papers.TrimmedKeyl487.TwoFlows

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

def etaSlope (t : ℝ) := t / (1-t)

theorem etaSlopeDerivative {t : ℝ} (ht : t < 1) :
    HasDerivAt TKBounds.sectorEta (etaSlope t) t := by
  have hu := (hasDerivAt_id t).neg.sub
    (((hasDerivAt_id t).const_sub 1).log (by linarith : 1-t ≠ 0))
  change HasDerivAt TKBounds.sectorEta (-1 - -1/(1-t)) t at hu
  apply hu.congr_deriv
  unfold etaSlope
  field_simp [show 1-t ≠ 0 by linarith]
  ring

theorem etaMultiplier {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ etaSlope t / 2 ∧ etaSlope t / 2 * (2 * (1-t)) = t := by
  have hp := sub_pos.mpr ht1
  unfold etaSlope
  exact ⟨by positivity,by field_simp⟩

end
end TrimmedKeyl487
