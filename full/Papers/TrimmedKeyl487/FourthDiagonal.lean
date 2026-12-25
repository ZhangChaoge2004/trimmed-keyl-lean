import Papers.TrimmedKeyl487.FourthOrder

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem fourthDiagonal {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    (U : FlagUnitary d) (i : Fin d) :
    (TKBounds.flagConjugate ((A*A)*(A*A)) U.val i i).re ≤
    (TKBounds.flagConjugate (A*A) U.val i i).re := by
  have hp := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (fourthRotate ha hn U))
  have hr := (Complex.nonneg_iff.mp (hp.diag_nonneg (i:=i))).1
  rw [Matrix.sub_apply,Complex.sub_re] at hr
  exact sub_nonneg.mp hr

end
end TrimmedKeyl487
