import Papers.TrimmedKeyl487.StaircaseMass

namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

def donationReal (i : Fin d) := (TKBounds.donationCoefficient h i).re

def donationShift (i : Fin d) := donationReal h i - (rowSize h i:ℝ)

theorem donationEqualRows {i j : Fin d}
    (he : TKBounds.rowsOfColumns h i = TKBounds.rowsOfColumns h j) :
    donationShift h i = donationShift h j := by
  have hr : rowSize h i = rowSize h j := he
  unfold donationShift donationReal
  rw [hr]
  have hclass : TKBounds.flagRowClass (TKBounds.rowsOfColumns h) i =
      TKBounds.flagRowClass (TKBounds.rowsOfColumns h) j := by
    simp [TKBounds.flagRowClass,he]
  simp only [TKBounds.donationCoefficient,TKBounds.classAverage,hclass]

theorem donationRealSum : ∑ i, donationReal h i = ((∑ b, (h b).val : ℕ) : ℝ) := by
  simpa only [Complex.re_sum,Complex.natCast_re,donationReal] using
    congrArg Complex.re (donationSum h)

end
end TrimmedKeyl487
