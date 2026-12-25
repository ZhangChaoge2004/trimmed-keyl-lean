import Papers.TrimmedKeyl487.FourthDiagonal

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

open TKBounds (rowEnergy flagConjugate)
theorem crossEnergy {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    (U : FlagUnitary d) (i : Fin d) :
    rowEnergy (flagConjugate (A*A) U.val) i ≤ rowEnergy (flagConjugate A U.val) i := by
  have hh : (A*A).IsHermitian := by rw [IsHermitian,conjTranspose_mul,ha.eq]
  rw [← rotateEnergy hh,← rotateEnergy ha]
  exact fourthDiagonal ha hn U i

end
end TrimmedKeyl487
