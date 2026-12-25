import Papers.TrimmedKeyl487.DonationNegative

namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem donationByRows (K : ℕ) (hk : rowCount h ≤ K) :
    donationMass h ≤ ((∑ b, (h b).val : ℕ) : ℝ) + 2*(K:ℝ)*d := by
  rw [donationMassEq,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (negativeDonationBound h K hk) (by norm_num))

theorem donationByStair :
    donationMass h ≤ ((∑ b, (h b).val : ℕ) : ℝ) + ((d^2/2:ℕ):ℝ) := by
  calc
    _ ≤ ∑ i, ((rowSize h i:ℝ) + |donationShift h i|) := by
      apply Finset.sum_le_sum
      intro i _
      have he : donationReal h i = (rowSize h i:ℝ) + donationShift h i := by
        unfold donationShift; ring
      exact (congrArg (fun x : ℝ => |x|) he).trans_le
        ((abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (Nat.cast_nonneg _)]))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Nat.cast_sum,boxesByRows]
      exact add_le_add le_rfl (stairAverageMass h)

end
end TrimmedKeyl487
