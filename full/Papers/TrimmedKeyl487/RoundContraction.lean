import Papers.TrimmedKeyl487.RoundReport
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

open QIT Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem roundContraction {A : CMatrix (Fin d)} (ha : ‖A‖ ≤ 1) :
    Aᴴ * A ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (posSemidef_conjTranspose_mul_self A).nonneg).mp
  rw [Matrix.l2_opNorm_conjTranspose_mul_self]
  exact (mul_le_mul ha ha (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem roundExpectation (B C : CMatrix (Fin d)) {A : CMatrix (Fin d)} (ha : ‖A‖ ≤ 1) :
    ‖(B*A).trace - (C*A).trace‖ ≤ traceNorm (B-C) := by
  rw [← trace_sub,← Matrix.sub_mul]
  exact traceNorm_variational_contraction_abs_trace_le _ _ (roundContraction ha)

end
end TrimmedKeyl487
