import Papers.TrimmedKeyl487.DonationMass

namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem trimDonationLower (hh : Antitone h) (K : ℕ) (i : Fin d) :
    -(K:ℝ) ≤ -(rowCount (shortCols h K):ℝ) ∧
    -(rowCount (shortCols h K):ℝ) ≤ donationReal (shortCols h K) i := by
  have hr := (trimmedRowBound h hh K).trans (min_le_left _ _)
  exact ⟨neg_le_neg (by exact_mod_cast hr),(TKBounds.donationShapeBounds _).2 i⟩

theorem trimDonationMass (hh : Antitone h) (K : ℕ) {N : ℕ} (hn : ∑ b, (h b).val = N) :
    donationMass (shortCols h K) ≤ (N:ℝ) + donationBudget d K := by
  have hr := (trimmedRowBound h hh K).trans (min_le_left _ _)
  apply (donationMassBound _ K hr).trans
  apply add_le_add_left _ _
  have he := (trimmedSize h hh K).symm.trans hn
  exact_mod_cast (show ∑ b, (shortCols h K b).val ≤ N by omega)

end
end TrimmedKeyl487
