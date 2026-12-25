import Papers.TrimmedKeyl487.PositiveRowIndex

open TKBounds
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem zeroRowBlock (i : Fin d) (hi : rowsOfColumns h i = 0) :
    (firstEqualRow (rowsOfColumns h) i).val = rowCount h ∧
    (lastEqualRow (rowsOfColumns h) i).val + 1 = d ∧
    donationReal h i = -(rowCount h:ℝ) := by
  let j : Fin d := ⟨d-1,by have := i.isLt; omega⟩
  have hj : i ≤ j := by change i.val ≤ d-1; omega
  have hz := Nat.eq_zero_of_le_zero ((TKBounds.rowsAntitone h hj).trans_eq hi)
  have hm : j ∈ flagRowClass (rowsOfColumns h) i := by simp [flagRowClass,hz,hi]
  rw [rowClassInterval _ (TKBounds.rowsAntitone h)] at hm
  have hlast : (lastEqualRow (rowsOfColumns h) i).val + 1 = d := by
    have hle := (Finset.mem_Icc.mp hm).2
    change d-1 ≤ (lastEqualRow (rowsOfColumns h) i).val at hle
    omega
  have he := endpointZeroStart h i hi
  refine ⟨he,hlast,?_⟩
  have hh : ((lastEqualRow (rowsOfColumns h) i).val:ℝ)+1 = d := by exact_mod_cast hlast
  rw [donationEndpoint,hi,Nat.cast_zero,he]
  linarith

end
end TrimmedKeyl487
