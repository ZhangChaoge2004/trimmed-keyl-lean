import Papers.TrimmedKeyl487.FlowElimination

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

variable [NeZero d]

def flowGenerator (A : CMatrix (Fin d)) (t : ℝ) :=
  modelGen h A + etaSlope t • modelGen h (A*A)

theorem flowInequality {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    deriv (flowL h A) t ≤ (1/2:ℝ) •
      (flowGenerator h A t * flowL h A t + flowL h A t * flowGenerator h A t) +
      (flowShift h A * etaSlope t) • flowL h A t := by
  rw [(flowDerivative h A t).deriv]
  apply (flowElimination h ha hn ht ht1).trans_eq
  simp only [flowGenerator,flowBracket,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]
  module

end
end TrimmedKeyl487
