import Papers.TrimmedKeyl487.GradientEnvelope
import Papers.TrimmedKeyl487.ReadCommutator

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem readPair {A D : CMatrix (Fin d)} (ha : A.IsHermitian) (hd : D.IsHermitian)
    (U : FlagUnitary d) :
    deriv (fun s => TKBounds.sectorRead h A (flagCurve hd U s)) 0 =
    2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (donationReal h i - donationReal h j) *
      (TKBounds.flagConjugate A U.val i j * TKBounds.flagConjugate D U.val j i).re := by
  rw [(readCurve h A hd U).deriv,TKBounds.sectorDirectional,
    TKBounds.qrPairExpansion _ (rotatedHerm ha U) (rotatedHerm hd U)]
  simp only [Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [TKBounds.upperPair,donationReal,hij,↓reduceIte]; ring
  · simp [TKBounds.upperPair,hij]

end
end TrimmedKeyl487
