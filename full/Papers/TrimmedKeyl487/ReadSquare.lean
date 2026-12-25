import Papers.TrimmedKeyl487.ReadPair

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

open TKBounds (flagConjugate rowEnergy)
theorem rotateSquare (A : CMatrix (Fin d)) (U : FlagUnitary d) :
    flagConjugate (A*A) U.val = flagConjugate A U.val * flagConjugate A U.val := by
  have hu := (Unitary.mem_iff.mp U.property).2
  calc
    _ = star U.val * (A * ((U.val * star U.val) * (A * U.val))) := by
      rw [hu,Matrix.one_mul]; simp [flagConjugate,Matrix.mul_assoc]
    _ = _ := by simp only [flagConjugate,Matrix.mul_assoc]

theorem rotateEnergy {A : CMatrix (Fin d)} (ha : A.IsHermitian)
    (U : FlagUnitary d) (i : Fin d) :
    (flagConjugate (A*A) U.val i i).re = rowEnergy (flagConjugate A U.val) i := by
  rw [rotateSquare,TKBounds.squareDiagonal (rotatedHerm ha U)]

theorem readSquare {A : CMatrix (Fin d)} (ha : A.IsHermitian) (U : FlagUnitary d) :
    deriv (fun s => TKBounds.sectorRead h A (flagCurve ha U s)) 0 =
    2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (donationReal h i - donationReal h j) * Complex.normSq (flagConjugate A U.val i j) := by
  rw [readPair h ha ha]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [rotatedHerm ha U i j]
  simp [Complex.mul_re,Complex.normSq_apply]

end
end TrimmedKeyl487
