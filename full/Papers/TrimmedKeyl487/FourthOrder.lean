import Papers.TrimmedKeyl487.ReadSelf
import Papers.TrimmedKeyl487.RoundContraction

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem fourthOrder {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1) :
    A ^ 4 ≤ A ^ 2 := by
  have hs := roundContraction hn
  rw [ha.eq] at hs
  have hf := star_left_conjugate_le_conjugate hs A
  simpa only [Matrix.star_eq_conjTranspose,ha.eq,Matrix.mul_one,pow_succ,pow_zero,
    Matrix.one_mul,Matrix.mul_assoc] using hf

theorem fourthRotate {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    (U : FlagUnitary d) :
    TKBounds.flagConjugate ((A*A)*(A*A)) U.val ≤ TKBounds.flagConjugate (A*A) U.val := by
  have hh : (A*A)*(A*A) ≤ A*A := by
    simpa only [pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc] using fourthOrder ha hn
  exact star_left_conjugate_le_conjugate hh U.val

end
end TrimmedKeyl487
