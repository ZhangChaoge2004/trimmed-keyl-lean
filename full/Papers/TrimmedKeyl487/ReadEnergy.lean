import Papers.TrimmedKeyl487.ReadSquare

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem donationRange (i j : Fin d) (hij : i ≤ j) :
    0 ≤ donationReal h i - donationReal h j ∧
    donationReal h i - donationReal h j ≤ donationReal h i + rowCount h := by
  have ht := TKBounds.donationShapeBounds h
  refine ⟨sub_nonneg.mpr (ht.1 hij),?_⟩
  have hu : -(rowCount h:ℝ) ≤ donationReal h j := ht.2 j
  linarith

theorem donationRowEnergy (H : CMatrix (Fin d)) (i : Fin d) :
    (∑ j ∈ Finset.univ.filter (fun j => i < j),
      (donationReal h i - donationReal h j) * Complex.normSq (H i j)) ∈
        Set.Icc 0 ((donationReal h i + rowCount h) * TKBounds.rowEnergy H i) := by
  have hp : 0 ≤ donationReal h i + rowCount h := by
    simpa using (donationRange h i i le_rfl).2
  constructor
  · exact Finset.sum_nonneg fun j hj => mul_nonneg
      (donationRange h i j (Finset.mem_filter.mp hj).2.le).1 (Complex.normSq_nonneg _)
  · rw [TKBounds.rowEnergy,Finset.mul_sum]
    apply LE.le.trans (Finset.sum_le_sum (fun j hj =>
      mul_le_mul_of_nonneg_right (donationRange h i j (Finset.mem_filter.mp hj).2.le).2
        (Complex.normSq_nonneg (H i j))))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => mul_nonneg hp (Complex.normSq_nonneg _)

end
end TrimmedKeyl487
