import Papers.TrimmedKeyl487.RoundContraction

open QIT Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem roundBound (h : Fin k → Fin (d+1)) (hh : Antitone h)
    (hsize : ∑ b, (h b).val = n) (hn : 0 < n) (K : ℕ) (U V : FlagUnitary d)
    {ξ : ℝ} (hx : ‖U.val-V.val‖ ≤ ξ) :
    traceNorm (reportMatrix h K n U - reportMatrix h K n V) ≤
      2*ξ*(1+donationBudget d K/n) := by
  have hp := (norm_nonneg _).trans hx
  apply (roundReport h K n U V hx).trans
  apply (mul_le_mul_of_nonneg_left (trimDonationMass h hh K hsize)
    (show 0 ≤ 2*ξ/n by positivity)).trans_eq
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

end
end TrimmedKeyl487
