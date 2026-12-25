import Papers.TrimmedKeyl487.FlowControl
import Mathlib.Tactic.Module

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

variable [NeZero d]

def flowBracket (A B : CMatrix (Fin d)) (t : ℝ) :=
  modelGen h B * flowL h A t + flowL h A t * modelGen h B

theorem flowSelfEq {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    flowSlope h A t = (1/2:ℝ) • flowBracket h A A t +
      (t/2) • keylFunctional h (weightedTurn h A A t) := by
  rw [flowBracket,keylDrift h ha ha]
  change keylFunctional h (weightedRead h A A t) = _
  module

theorem flowCrossEq {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    flowBracket h A (A*A) t + (2 * flowShift h A) • flowL h A t =
      (2:ℝ) • flowH h A t - t • keylFunctional h (weightedTurn h A (A*A) t) := by
  have hb : (A*A).IsHermitian := by rw [IsHermitian,conjTranspose_mul,ha.eq]
  rw [flowBracket,keylDrift h ha hb,flowAuxiliary]
  module

theorem twoFlows {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    flowSlope h A t ≤ (1/2:ℝ) • flowBracket h A A t + t • flowH h A t ∧
    (2 * (1-t)) • flowH h A t ≤ flowBracket h A (A*A) t +
      (2 * flowShift h A) • flowL h A t := by
  rw [flowSelfEq h ha,flowCrossEq h ha]
  constructor
  · apply add_le_add le_rfl
    calc
      _ ≤ (t/2) • ((2:ℝ) • flowH h A t) :=
        smul_le_smul_of_nonneg_left (flowControl h (weightedSelfLe h ha t)) (by positivity)
      _ = _ := by module
  · calc
      _ = (2:ℝ) • flowH h A t - t • ((2:ℝ) • flowH h A t) := by module
      _ ≤ _ := sub_le_sub_left
        (smul_le_smul_of_nonneg_left (flowControl h (weightedCrossLe h ha hn t)) ht) _

end
end TrimmedKeyl487
