import Papers.TrimmedKeyl487.FlowResidual

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]

theorem flowTransportDerivative {A : CMatrix (Fin d)} (ha : A.IsHermitian)
    {t : ℝ} (ht : t < 1) :
    HasDerivAt (flowIntegrated h A) (flowTransport h A t) t := by
  have hu := (flowScaleDerivative h A ht).smul
    (((factorRightVelocity h ha ht).mul (flowDerivative h A t)).mul (factorVelocity h ha ht))
  apply hu.congr_deriv
  simp only [Pi.mul_apply,flowTransport,flowResidual,Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  module

end
end TrimmedKeyl487
