import Papers.TrimmedKeyl487.DonationWeight

namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem stairAverageMass :
    ∑ i, |donationShift h i| ≤ ((d^2/2 : ℕ) : ℝ) := by
  let w := fun i => if 0 ≤ donationShift h i then (1:ℝ) else -1
  have hw (i j) (hij : TKBounds.rowsOfColumns h i = TKBounds.rowsOfColumns h j) :
      w i = w j := by simp only [w,donationEqualRows h hij]
  have he (i : Fin d) : |donationShift h i| = donationShift h i * w i := by
    unfold w
    split
    · rename_i hi; rw [abs_of_nonneg hi,mul_one]
    · rename_i hi; rw [abs_of_neg (lt_of_not_ge hi),mul_neg_one]
  simp_rw [he]
  rw [donationWeighted h w hw,← stairMassEq]
  apply Finset.sum_le_sum
  intro i _
  unfold w
  split
  · rw [mul_one]; exact le_abs_self _
  · rw [mul_neg_one]; exact neg_le_abs _

end
end TrimmedKeyl487
