import Papers.TrimmedKeyl487.KeylFunctional
import QIT.Information.Renyi.FrankLieb.ScalarOperator

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

variable [NeZero d]

theorem keylMonotone : Monotone (keylFunctional h) := by
  intro f g hfg
  rw [← sub_nonneg,← map_sub]
  change 0 ≤ keylMoment h ⇑(g-f)
  rw [← keylWeightIntegral h (g-f)]
  apply Matrix.nonneg_iff_posSemidef.mpr
  refine QIT.cMatrix_integral_posSemidef_of_ae (keylWeightIntegrable h (g-f)) ?_
  filter_upwards with U
  exact (keylPositive h U).smul (sub_nonneg.mpr (hfg U) : 0 ≤ g U - f U)

end
end TrimmedKeyl487
