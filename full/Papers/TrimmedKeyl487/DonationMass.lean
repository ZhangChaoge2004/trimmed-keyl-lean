import Papers.TrimmedKeyl487.DonationRowBound

namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

def donationBudget (d K : ℕ) : ℝ := min (2*(K:ℝ)*d) ((d^2/2:ℕ):ℝ)

theorem donationBudgetNonneg (d K : ℕ) : 0 ≤ donationBudget d K := by
  unfold donationBudget
  positivity

theorem donationMassBound (K : ℕ) (hk : rowCount h ≤ K) :
    donationMass h ≤ ((∑ b, (h b).val : ℕ) : ℝ) + donationBudget d K := by
  rw [donationBudget,add_min]
  exact le_min (donationByRows h K hk) (donationByStair h)

end
end TrimmedKeyl487
