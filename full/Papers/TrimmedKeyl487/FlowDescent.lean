import Papers.TrimmedKeyl487.FlowTransport

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]

theorem flowTransportNonpos {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    flowTransport h A t ≤ 0 := by
  have he := star_left_conjugate_le_conjugate (flowResidualNonpos h ha hn ht ht1)
    (flowFactor h A t)
  rw [Matrix.star_eq_conjTranspose,(flowFactorStar h ha t).eq,
    Matrix.mul_zero,Matrix.zero_mul] at he
  exact (smul_le_smul_of_nonneg_left he
    (show 0 ≤ flowScale h A t from (Real.exp_pos _).le)).trans_eq (smul_zero _)

theorem flowDescent {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    deriv (flowIntegrated h A) t ≤ 0 := by
  rw [(flowTransportDerivative h ha ht1).deriv]
  exact flowTransportNonpos h ha hn ht ht1

end
end TrimmedKeyl487
