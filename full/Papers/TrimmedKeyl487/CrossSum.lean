import Papers.TrimmedKeyl487.CrossPair

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

open TKBounds (flagConjugate rowEnergy)
theorem crossSum {A D : CMatrix (Fin d)} (ha : A.IsHermitian) (hd : D.IsHermitian)
    (U : FlagUnitary d) :
    |deriv (fun s => TKBounds.sectorRead h A (flagCurve hd U s)) 0| ≤
    ∑ i, (donationReal h i + rowCount h) *
      (rowEnergy (flagConjugate A U.val) i + rowEnergy (flagConjugate D U.val) i) := by
  rw [(readCurve h A hd U).deriv,TKBounds.sectorDirectional,
    TKBounds.qrPairExpansion _ (rotatedHerm ha U) (rotatedHerm hd U)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [rowEnergy,rowEnergy,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => donationCrossPair h (rotatedHerm hd U) i j

end
end TrimmedKeyl487
