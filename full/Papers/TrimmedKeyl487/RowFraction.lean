import Papers.TrimmedKeyl487.RowMultiplicity
import Papers.TrimmedKeyl487.HookContent

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n b : ℕ} [NeZero d]

theorem rowFraction (n : ℕ) (h : b ≤ d) :
    (sectorDim (rowLabel d n) b : ℝ) / sectorDim (rowLabel d n) d =
      ∏ j ∈ Finset.range n, (((b : ℝ)+j)/((d:ℝ)+j)) := by
  rw [hookContentRatio _ h,Finset.prod_eq_single (0 : Fin d)]
  · simp [rowLabelSize]
  · intro i _ hi
    simp [rowLabelSize,hi]
  · simp

theorem rowFractionOne (d n : ℕ) [NeZero d] :
    (sectorDim (rowLabel d n) d : ℝ)⁻¹ =
      ∏ j ∈ Finset.range n, ((1+(j:ℝ))/((d:ℝ)+j)) := by
  simpa only [(rowMultiplicity d n).2,Nat.cast_one,one_div] using
    rowFraction n (show 1 ≤ d from Nat.pos_of_ne_zero (NeZero.ne _))

end
end TrimmedKeyl487
