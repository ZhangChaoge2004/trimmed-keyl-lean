import Papers.TrimmedKeyl487.FlowWeighted

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

variable [NeZero d]

theorem flowAuxiliary (A : CMatrix (Fin d)) (t : ℝ) :
    flowH h A t = keylFunctional h (weightedRead h A (A*A) t) +
      flowShift h A • flowL h A t := by
  let w : C(FlagUnitary d,ℝ) := ⟨_,flowWeightContinuous h A t⟩
  have hw : weightedEnvelope h A t = weightedRead h A (A*A) t + flowShift h A • w := by
    ext U
    change (TKBounds.sectorRead h (A*A) U + flowShift h A) * flowWeight h A t U =
      TKBounds.sectorRead h (A*A) U * flowWeight h A t U + flowShift h A * flowWeight h A t U
    rw [add_mul]
  change keylFunctional h (weightedEnvelope h A t) = _
  rw [hw,map_add,map_smul]
  rfl

theorem flowControl {A B : CMatrix (Fin d)} {t : ℝ}
    (hle : weightedTurn h A B t ≤ (2:ℝ) • weightedEnvelope h A t) :
    keylFunctional h (weightedTurn h A B t) ≤ (2:ℝ) • flowH h A t := by
  have hr := keylMonotone h hle
  rw [map_smul] at hr
  exact hr

end
end TrimmedKeyl487
