import Papers.TrimmedKeyl487.ZeroRowBlock

open TKBounds
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem lastDonation (i : Fin d) (hi : i.val+1=d) :
    (rowCount h < d → donationReal h i = -(rowCount h:ℝ)) ∧
    (rowCount h = d →
      donationReal h i = (rowsOfColumns h i:ℝ) - (firstEqualRow (rowsOfColumns h) i).val ∧
      2-(d:ℝ) ≤ donationReal h i ∧ -(d:ℝ) < donationReal h i) := by
  constructor
  · intro hk
    have hz : rowsOfColumns h i = 0 := Nat.eq_zero_of_not_pos fun hv => by
      have := (positiveRowIndex h i).mpr hv
      omega
    exact (zeroRowBlock h i hz).2.2
  · intro hk
    have hp : (1:ℝ) ≤ rowsOfColumns h i := by
      exact_mod_cast (show 1 ≤ rowsOfColumns h i from (positiveRowIndex h i).mp (by omega))
    have he : ((lastEqualRow (rowsOfColumns h) i).val:ℝ)+1=d := by
      exact_mod_cast endpointLast h i hi
    have hf : ((firstEqualRow (rowsOfColumns h) i).val:ℝ)+1 ≤ d := by
      exact_mod_cast (show (firstEqualRow (rowsOfColumns h) i).val+1 ≤ d from
        (firstEqualRow (rowsOfColumns h) i).isLt)
    rw [donationEndpoint]
    refine ⟨?_,?_,?_⟩ <;> linarith

end
end TrimmedKeyl487
