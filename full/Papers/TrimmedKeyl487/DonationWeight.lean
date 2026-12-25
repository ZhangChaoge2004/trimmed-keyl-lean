import Papers.TrimmedKeyl487.DonationShift

namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem donationWeighted (w : Fin d → ℝ)
    (hw : ∀ i j, TKBounds.rowsOfColumns h i = TKBounds.rowsOfColumns h j → w i = w j) :
    ∑ i, donationShift h i * w i = ∑ i, stairShift i * w i := by
  have he := TKBounds.sumClassAverage (TKBounds.rowsOfColumns h)
    (TKBounds.unaveragedCoefficient (TKBounds.rowsOfColumns h))
    (fun i => (w i : ℂ)) (fun i j hij => by rw [hw i j hij])
  have hre := congrArg Complex.re he
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] at hre
  have ha (i : Fin d) :
      (TKBounds.unaveragedCoefficient (TKBounds.rowsOfColumns h) i).re =
      (rowSize h i:ℝ) + stairShift i := by
    change ((rowSize h i : ℂ) + d - 1 - 2*i.val).re = _
    simp [stairShift]
    ring
  simp_rw [ha,add_mul] at hre
  rw [Finset.sum_add_distrib] at hre
  simp only [donationShift,sub_mul,Finset.sum_sub_distrib]
  exact sub_eq_of_eq_add' hre

end
end TrimmedKeyl487
