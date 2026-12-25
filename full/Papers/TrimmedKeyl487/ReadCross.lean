import Papers.TrimmedKeyl487.CrossSum

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

open TKBounds (flagConjugate rowEnergy)
theorem crossSquareSum {A : CMatrix (Fin d)} (ha : A.IsHermitian)
    (U : FlagUnitary d) :
    (∑ i, (donationReal h i + rowCount h) *
      (rowEnergy (flagConjugate A U.val) i + rowEnergy (flagConjugate (A*A) U.val) i)) =
    ∑ i, (donationReal h i + rowCount h) *
      ((flagConjugate (A*A) U.val i i).re + (flagConjugate ((A*A)*(A*A)) U.val i i).re) := by
  have hh : (A*A).IsHermitian := by rw [IsHermitian,conjTranspose_mul,ha.eq]
  simp only [rotateEnergy ha,rotateEnergy hh]

theorem readCross {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    (U : FlagUnitary d) :
    |deriv (fun s => TKBounds.sectorRead h A
      (flagCurve (B:=A*A) (by rw [IsHermitian,conjTranspose_mul,ha.eq]) U s)) 0| ≤
      2 * gradientEnvelope h A U := by
  have hh : (A*A).IsHermitian := by rw [IsHermitian,conjTranspose_mul,ha.eq]
  refine (crossSum h ha hh U).trans ?_
  rw [gradientEnvelopeSum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hp : 0 ≤ donationReal h i + rowCount h := by
    simpa using (donationRange h i i le_rfl).2
  rw [rotateEnergy ha,← mul_assoc,mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [two_mul]; exact add_le_add_right (crossEnergy ha hn U i) _) hp

end
end TrimmedKeyl487
