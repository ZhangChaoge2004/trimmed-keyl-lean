import Papers.TrimmedKeyl487.DonationShift

open TKBounds
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem endpointContains (i : Fin d) :
    firstEqualRow (rowsOfColumns h) i ≤ i ∧ i ≤ lastEqualRow (rowsOfColumns h) i := by
  rw [← Finset.mem_Icc,← rowClassInterval _ (TKBounds.rowsAntitone h)]
  simp [flagRowClass]

theorem endpointRows (i : Fin d) :
    rowsOfColumns h (firstEqualRow (rowsOfColumns h) i) = rowsOfColumns h i ∧
    rowsOfColumns h (lastEqualRow (rowsOfColumns h) i) = rowsOfColumns h i := by
  have h1 : firstEqualRow (rowsOfColumns h) i ∈ flagRowClass (rowsOfColumns h) i :=
    Finset.min'_mem _ _
  have h2 : lastEqualRow (rowsOfColumns h) i ∈ flagRowClass (rowsOfColumns h) i :=
    Finset.max'_mem _ _
  exact ⟨(Finset.mem_filter.mp h1).2,(Finset.mem_filter.mp h2).2⟩

theorem donationEndpoint (i : Fin d) :
    donationReal h i = (rowsOfColumns h i:ℝ)+d-1-
      (firstEqualRow (rowsOfColumns h) i).val-(lastEqualRow (rowsOfColumns h) i).val := by
  rw [donationReal,donationEndpoints]
  simp

end
end TrimmedKeyl487
