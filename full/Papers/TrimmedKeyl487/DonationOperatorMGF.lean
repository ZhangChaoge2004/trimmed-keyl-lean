import Papers.TrimmedKeyl487.FlowEndpoint
import Papers.TrimmedKeyl487.CartanOrder


open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]


theorem donationOperatorMGF {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    keylMoment h (fun U => Real.exp (t * TKBounds.sectorRead h A U)) ≤
      exp (t • modelGen h A + TKBounds.sectorEta t • modelGen h (A*A) +
        ((rowCount h : ℝ) * (A*A).trace.re * TKBounds.sectorEta t) • 1) := by
  rw [TKBounds.cartanShiftExponential]
  exact flowEndpoint h ha hn ht ht1

end
end TrimmedKeyl487
