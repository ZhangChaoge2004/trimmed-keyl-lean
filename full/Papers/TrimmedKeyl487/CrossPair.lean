import Papers.TrimmedKeyl487.CrossEnergy

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem crossPairMagnitude (z w : ℂ) :
    2 * |(z * star w).re| ≤ Complex.normSq z + Complex.normSq w := by
  have hh := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (z * star w)) (show (0:ℝ) ≤ 2 by norm_num)
  rw [norm_mul,norm_star] at hh
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  exact hh.trans (by nlinarith only [sq_nonneg (‖z‖ - ‖w‖)])

theorem donationCrossPair {H L : CMatrix (Fin d)} (hl : TKBounds.Herm L) (i j : Fin d) :
    |(donationReal h i - donationReal h j) * TKBounds.upperPair H L i j| ≤
      (donationReal h i + rowCount h) * (Complex.normSq (H i j) + Complex.normSq (L i j)) := by
  have hp : 0 ≤ donationReal h i + rowCount h := by
    simpa using (donationRange h i i le_rfl).2
  by_cases hij : i < j
  · obtain ⟨ha,hb⟩ := donationRange h i j hij.le
    rw [TKBounds.upperPair,ite_eq_left hij,abs_mul,abs_of_nonneg ha,hl i j,abs_mul,
      abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact mul_le_mul hb (crossPairMagnitude _ _) (mul_nonneg (by norm_num) (abs_nonneg _)) hp
  · simpa [TKBounds.upperPair,hij] using mul_nonneg hp
      (add_nonneg (Complex.normSq_nonneg (H i j)) (Complex.normSq_nonneg (L i j)))

end
end TrimmedKeyl487
