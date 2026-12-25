import Papers.TrimmedKeyl487.StaircaseAverage

namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

def negativeDonation := ∑ i ∈ Finset.univ.filter (fun i => donationReal h i < 0), -donationReal h i

def donationMass := ∑ i, |donationReal h i|

theorem donationMassEq :
    donationMass h = ((∑ b, (h b).val : ℕ) : ℝ) + 2*negativeDonation h := by
  rw [donationMass,← donationRealSum,negativeDonation,Finset.sum_filter,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split
  · rename_i hi; rw [abs_of_neg hi]; ring
  · rename_i hi; rw [abs_of_nonneg (le_of_not_gt hi)]; ring

theorem negativeDonationBound (K : ℕ) (hk : rowCount h ≤ K) :
    negativeDonation h ≤ (K:ℝ)*d := by
  have hb (i : Fin d) : -((rowCount h):ℝ) ≤ donationReal h i :=
    (TKBounds.donationShapeBounds h).2 i
  have hkr : (rowCount h:ℝ) ≤ K := by exact_mod_cast hk
  rw [negativeDonation,Finset.sum_filter]
  calc
    _ ≤ ∑ _ : Fin d, (K:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (neg_le.mp (hb i)).trans hkr
      · positivity
    _ = _ := by simp [mul_comm]

end
end TrimmedKeyl487
