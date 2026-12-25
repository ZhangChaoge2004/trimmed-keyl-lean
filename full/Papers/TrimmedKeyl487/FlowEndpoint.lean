import Papers.TrimmedKeyl487.FlowInverse


open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))
variable [NeZero d]


theorem flowWeightedLe {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    flowScale h A t • flowL h A t ≤ exp (flowExponent h A t) := by
  have he := star_left_conjugate_le_conjugate (flowIntegratedLeOne h ha hn ht ht1)
    (flowInverse h A t)
  obtain ⟨hl,hr⟩ := flowInverseCancel h A t
  rw [Matrix.star_eq_conjTranspose,(flowInverseStar h ha t).eq,Matrix.mul_one,
    flowInverseSquare,flowIntegrated,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hl,Matrix.one_mul,Matrix.mul_assoc,hr,
    Matrix.mul_one] at he
  exact he

theorem flowEndpoint {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    flowL h A t ≤ Real.exp (flowShift h A * TKBounds.sectorEta t) •
      exp (flowExponent h A t) := by
  have he := smul_le_smul_of_nonneg_left (flowWeightedLe h ha hn ht ht1)
    (Real.exp_pos (flowShift h A * TKBounds.sectorEta t)).le
  rwa [flowScale,smul_smul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_smul] at he

end
end TrimmedKeyl487
