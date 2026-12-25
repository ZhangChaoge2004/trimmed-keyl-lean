import Papers.TrimmedKeyl487.DonationEndpoint

open TKBounds
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem neighborRows (i j : Fin d)
    (hij : (lastEqualRow (rowsOfColumns h) i).val + 1 =
      (firstEqualRow (rowsOfColumns h) j).val) :
    rowsOfColumns h j + 1 ≤ rowsOfColumns h i := by
  have hi := (endpointContains h i).2
  have hj := (endpointContains h j).1
  have hle : i ≤ j := by omega
  have hr := TKBounds.rowsAntitone h hle
  by_contra! hn
  have he : rowsOfColumns h j = rowsOfColumns h i := by omega
  have hm : j ∈ flagRowClass (rowsOfColumns h) i := by simp [flagRowClass,he]
  rw [rowClassInterval _ (TKBounds.rowsAntitone h)] at hm
  have := (Finset.mem_Icc.mp hm).2
  omega

end
end TrimmedKeyl487
