import Papers.TrimmedKeyl487.NeighborRows

open TKBounds
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem donationGap (i j : Fin d)
    (hij : (lastEqualRow (rowsOfColumns h) i).val + 1 =
      (firstEqualRow (rowsOfColumns h) j).val) :
    donationReal h i - donationReal h j =
      ((rowsOfColumns h i:ℝ)-rowsOfColumns h j) +
      (((lastEqualRow (rowsOfColumns h) j).val:ℝ)-(firstEqualRow (rowsOfColumns h) i).val+1) ∧
    3 ≤ donationReal h i - donationReal h j := by
  have hri := endpointContains h i
  have hrj := endpointContains h j
  have hc : ((lastEqualRow (rowsOfColumns h) i).val:ℝ) + 1 =
      (firstEqualRow (rowsOfColumns h) j).val := by exact_mod_cast hij
  have hd : ((firstEqualRow (rowsOfColumns h) i).val:ℝ) + 1 ≤
      (lastEqualRow (rowsOfColumns h) j).val := by
    exact_mod_cast (show (firstEqualRow (rowsOfColumns h) i).val + 1 ≤
      (lastEqualRow (rowsOfColumns h) j).val by omega)
  have he : (rowsOfColumns h j:ℝ)+1 ≤ rowsOfColumns h i := by
    exact_mod_cast neighborRows h i j hij
  rw [donationEndpoint,donationEndpoint]
  constructor <;> linarith

end
end TrimmedKeyl487
